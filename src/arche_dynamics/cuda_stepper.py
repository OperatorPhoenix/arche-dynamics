"""arche_dynamics.cuda_stepper -- Zero-Dependency `0.0`-ULP Direct-PTX CUDA Driver Stepper.

Executes any unit-rate `TheiaCircuit` directly on NVIDIA GPUs via `ctypes` -> `nvcuda.dll` / `libcuda.so.1`
(zero PyTorch/CuPy/nvcc runtime dependency, pure Python stdlib + NumPy fallback when no GPU is present):
  - Exact IEEE-754 `.rn.f32` round-to-nearest-even PTX instructions (`0` FMA contraction), matching
    `theia.core.readout.recon_step_f32` to `0.0` ULPs on every step.
  - Persistent VRAM ping-pong state buffers (`d_z[0]`, `d_z[1]`) + on-GPU negative-cone atomic monitor.
  - Auto-selects the NVIDIA GPU with the largest free VRAM when `device_id=None`.

Strictly `-B -O`-safe (`0` bare `assert` statements).
"""
from __future__ import annotations

import ctypes
import os
import struct
import sys
import threading
from typing import Any, Sequence

import numpy as np

from .schema import (
    F32,
    GL_F32,
    G_F32,
    CIRCUIT_EDGE16_DTYPE,
    TheiaCircuit,
    TAU_F32,
    coerce_circuit,
    theia_check,
)

_CU_JIT_ERROR_LOG_BUFFER = 5
_CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES = 6
WORK_Q24_SCALE_F32: np.float32 = F32(16777216.0)
WORK_Q24_SCALE_F64: float = 16777216.0

_PTX_ONE_LAW_STEP: bytes = (
    ".version 7.0\n"
    ".target sm_70\n"
    ".address_size 64\n"
    ".visible .entry kern_ol1_step(\n"
    " .param .u64 p_z_cur,\n"
    " .param .u64 p_z_nxt,\n"
    " .param .u64 p_row_off,\n"
    " .param .u64 p_edges,\n"
    " .param .u64 p_sens_slot,\n"
    " .param .u64 p_mot_slot,\n"
    " .param .u64 p_u_sens,\n"
    " .param .u64 p_out_mot,\n"
    " .param .u64 p_neg_bits,\n"
    " .param .u64 p_work_q24,\n"
    " .param .u32 p_n_coords,\n"
    " .param .f32 p_g,\n"
    " .param .f32 p_gl,\n"
    " .param .f32 p_tau\n"
    ") {\n"
    " .reg .pred %p<18>;\n"
    " .reg .b32 %r<18>;\n"
    " .reg .b64 %rd<20>;\n"
    " .reg .f32 %f<21>;\n"
    " mov.u32 %r0, %ctaid.x;\n"
    " mov.u32 %r1, %ntid.x;\n"
    " mov.u32 %r2, %tid.x;\n"
    " mad.lo.u32 %r3, %r0, %r1, %r2;\n"
    " ld.param.u32 %r4, [p_n_coords];\n"
    " setp.ge.u32 %p0, %r3, %r4;\n"
    " @%p0 bra DONE;\n"
    " cvt.u64.u32 %rd0, %r3;\n"
    " shl.b64 %rd1, %rd0, 2;\n"
    " ld.param.u64 %rd2, [p_row_off];\n"
    " add.u64 %rd2, %rd2, %rd1;\n"
    " ld.global.s32 %r5, [%rd2];\n"
    " ld.global.s32 %r6, [%rd2+4];\n"
    " ld.param.u64 %rd3, [p_z_cur];\n"
    " ld.param.u64 %rd4, [p_edges];\n"
    " mov.f32 %f0, 0f00000000;\n"
    " mov.f32 %f1, 0f00000000;\n"
    "EDGE_LOOP:\n"
    " setp.ge.s32 %p1, %r5, %r6;\n"
    " @%p1 bra EDGE_DONE;\n"
    " cvt.u64.s32 %rd5, %r5;\n"
    " shl.b64 %rd5, %rd5, 4;\n"
    " add.u64 %rd5, %rd4, %rd5;\n"
    " ld.global.v4.b32 {%r7, %r8, %r9, %r10}, [%rd5];\n"
    " cvt.u64.s32 %rd6, %r7;\n"
    " shl.b64 %rd6, %rd6, 2;\n"
    " add.u64 %rd6, %rd3, %rd6;\n"
    " ld.global.f32 %f2, [%rd6];\n"
    " setp.lt.s32 %p2, %r8, 0;\n"
    " @%p2 bra CHECK_P0;\n"
    " cvt.u64.s32 %rd6, %r8;\n"
    " shl.b64 %rd6, %rd6, 2;\n"
    " add.u64 %rd6, %rd3, %rd6;\n"
    " ld.global.f32 %f3, [%rd6];\n"
    " mul.rn.f32 %f2, %f2, %f3;\n"
    " setp.lt.s32 %p3, %r9, 0;\n"
    " @%p3 bra CHECK_P0;\n"
    " cvt.u64.s32 %rd6, %r9;\n"
    " shl.b64 %rd6, %rd6, 2;\n"
    " add.u64 %rd6, %rd3, %rd6;\n"
    " ld.global.f32 %f3, [%rd6];\n"
    " mul.rn.f32 %f2, %f2, %f3;\n"
    "CHECK_P0:\n"
    " setp.eq.f32 %p4, %f2, 0f00000000;\n"
    " @%p4 bra EDGE_NEXT;\n"
    " and.b32 %r11, %r10, 15;\n"
    " sub.s32 %r11, %r11, 1;\n"
    " shr.s32 %r12, %r10, 4;\n"
    " cvt.rn.f32.s32 %f4, %r12;\n"
    " mul.rn.f32 %f5, %f4, %f2;\n"
    " setp.gt.s32 %p5, %r11, 0;\n"
    " @%p5 add.rn.f32 %f0, %f0, %f5;\n"
    " setp.lt.s32 %p6, %r11, 0;\n"
    " @%p6 sub.rn.f32 %f0, %f0, %f5;\n"
    " abs.f32 %f6, %f2;\n"
    " mul.rn.f32 %f7, %f4, %f6;\n"
    " add.rn.f32 %f1, %f1, %f7;\n"
    "EDGE_NEXT:\n"
    " add.s32 %r5, %r5, 1;\n"
    " bra EDGE_LOOP;\n"
    "EDGE_DONE:\n"
    " ld.param.u64 %rd7, [p_sens_slot];\n"
    " add.u64 %rd7, %rd7, %rd1;\n"
    " ld.global.s32 %r13, [%rd7];\n"
    " mov.f32 %f8, 0f00000000;\n"
    " setp.lt.s32 %p7, %r13, 0;\n"
    " @%p7 bra HAVE_UI;\n"
    " ld.param.u64 %rd8, [p_u_sens];\n"
    " setp.eq.u64 %p8, %rd8, 0;\n"
    " @%p8 bra HAVE_UI;\n"
    " cvt.u64.s32 %rd9, %r13;\n"
    " shl.b64 %rd9, %rd9, 2;\n"
    " add.u64 %rd9, %rd8, %rd9;\n"
    " ld.global.f32 %f8, [%rd9];\n"
    "HAVE_UI:\n"
    " mov.f32 %f9, 0f00000000;\n"
    " setp.eq.f32 %p7, %f8, 0f00000000;\n"
    " setp.eq.f32 %p8, %f1, 0f00000000;\n"
    " and.pred %p9, %p7, %p8;\n"
    " @%p9 bra STORE_Y;\n"
    " ld.param.f32 %f14, [p_g];\n"
    " ld.param.f32 %f15, [p_gl];\n"
    " ld.param.f32 %f16, [p_tau];\n"
    " neg.f32 %f17, %f16;\n"
    " mul.rn.f32 %f10, %f0, %f14;\n"
    " add.rn.f32 %f10, %f8, %f10;\n"
    " mul.rn.f32 %f11, %f1, %f14;\n"
    " abs.f32 %f12, %f8;\n"
    " add.rn.f32 %f12, %f15, %f12;\n"
    " add.rn.f32 %f11, %f12, %f11;\n"
    " div.rn.f32 %f13, %f10, %f11;\n"
    " setp.gt.f32 %p10, %f13, %f16;\n"
    " @%p10 sub.rn.f32 %f9, %f13, %f16;\n"
    " @%p10 bra STORE_Y;\n"
    " setp.lt.f32 %p11, %f13, %f17;\n"
    " @%p11 add.rn.f32 %f9, %f13, %f16;\n"
    "STORE_Y:\n"
    " ld.param.u64 %rd10, [p_z_nxt];\n"
    " add.u64 %rd10, %rd10, %rd1;\n"
    " st.global.f32 [%rd10], %f9;\n"
    " setp.lt.f32 %p12, %f9, 0f00000000;\n"
    " @!%p12 bra CHECK_MOT;\n"
    " ld.param.u64 %rd13, [p_neg_bits];\n"
    " setp.eq.u64 %p13, %rd13, 0;\n"
    " @%p13 bra CHECK_MOT;\n"
    " mov.b32 %r15, %f9;\n"
    " and.b32 %r15, %r15, 2147483647;\n"
    " atom.global.max.u32 %r16, [%rd13], %r15;\n"
    "CHECK_MOT:\n"
    " setp.ge.s32 %p14, %r13, 0;\n"
    " @%p14 bra CHECK_MOT_OUT;\n"
    " ld.param.u64 %rd15, [p_work_q24];\n"
    " setp.eq.u64 %p15, %rd15, 0;\n"
    " @%p15 bra CHECK_MOT_OUT;\n"
    " add.u64 %rd16, %rd3, %rd1;\n"
    " ld.global.f32 %f18, [%rd16];\n"
    " sub.rn.f32 %f19, %f9, %f18;\n"
    " abs.f32 %f19, %f19;\n"
    " setp.eq.f32 %p16, %f19, 0f00000000;\n"
    " @%p16 bra CHECK_MOT_OUT;\n"
    " mul.rn.f32 %f20, %f19, 0f4b800000;\n"
    " cvt.rni.u64.f32 %rd17, %f20;\n"
    " setp.eq.u64 %p17, %rd17, 0;\n"
    " @%p17 bra CHECK_MOT_OUT;\n"
    " atom.global.add.u64 %rd18, [%rd15], %rd17;\n"
    "CHECK_MOT_OUT:\n"
    " ld.param.u64 %rd11, [p_mot_slot];\n"
    " add.u64 %rd11, %rd11, %rd1;\n"
    " ld.global.s32 %r14, [%rd11];\n"
    " setp.lt.s32 %p10, %r14, 0;\n"
    " @%p10 bra DONE;\n"
    " ld.param.u64 %rd12, [p_out_mot];\n"
    " setp.eq.u64 %p11, %rd12, 0;\n"
    " @%p11 bra DONE;\n"
    " cvt.u64.s32 %rd14, %r14;\n"
    " shl.b64 %rd14, %rd14, 2;\n"
    " add.u64 %rd14, %rd12, %rd14;\n"
    " st.global.f32 [%rd14], %f9;\n"
    "DONE:\n"
    " ret;\n"
    "}\n"
    ".visible .entry kern_ol1_step_batched(\n"
    " .param .u64 p_z_cur,\n"
    " .param .u64 p_z_nxt,\n"
    " .param .u64 p_row_off,\n"
    " .param .u64 p_edges,\n"
    " .param .u64 p_n_coords_b,\n"
    " .param .u64 p_sens_slot,\n"
    " .param .u64 p_mot_slot,\n"
    " .param .u64 p_u_sens,\n"
    " .param .u64 p_out_mot,\n"
    " .param .u64 p_neg_bits,\n"
    " .param .u64 p_work_q24,\n"
    " .param .u64 p_freeze_u8,\n"
    " .param .u64 p_act_rows,\n"
    " .param .u32 p_act_cap,\n"
    " .param .u32 p_act_limit,\n"
    " .param .u32 p_even_freeze_fast,\n"
    " .param .u32 p_n_stride,\n"
    " .param .u32 p_n_sens,\n"
    " .param .u32 p_n_mot,\n"
    " .param .f32 p_g,\n"
    " .param .f32 p_gl,\n"
    " .param .f32 p_tau\n"
    ") {\n"
    " .shared .align 8 .u64 s_work[256];\n"
    " .reg .pred %p<26>;\n"
    " .reg .b32 %r<30>;\n"
    " .reg .b64 %rd<40>;\n"
    " .reg .f32 %f<21>;\n"
    " mov.u32 %r0, %ctaid.x;\n"
    " mov.u32 %r1, %ntid.x;\n"
    " mov.u32 %r2, %tid.x;\n"
    " mad.lo.u32 %r24, %r0, %r1, %r2;\n"
    " mov.u32 %r18, %ctaid.y;\n"
    " cvt.u64.u32 %rd16, %r18;\n"
    " shl.b64 %rd17, %rd16, 2;\n"
    " mov.u64 %rd28, 0;\n"
    " ld.param.u64 %rd31, [p_freeze_u8];\n"
    " setp.eq.u64 %p18, %rd31, 0;\n"
    " @%p18 bra BNOT_FROZEN_EARLY;\n"
    " add.u64 %rd31, %rd31, %rd16;\n"
    " ld.global.u8 %r22, [%rd31];\n"
    " setp.eq.u32 %p19, %r22, 0;\n"
    " @%p19 bra BNOT_FROZEN_EARLY;\n"
    " ld.param.u32 %r25, [p_even_freeze_fast];\n"
    " setp.eq.u32 %p20, %r25, 0;\n"
    " @%p20 bra BFROZEN_RESOLVE;\n"
    " ld.param.u64 %rd12, [p_out_mot];\n"
    " setp.eq.u64 %p21, %rd12, 0;\n"
    " @%p21 ret;\n"
    "BFROZEN_RESOLVE:\n"
    " ld.param.u64 %rd33, [p_act_rows];\n"
    " setp.eq.u64 %p22, %rd33, 0;\n"
    " @%p22 bra BFROZEN_FULL_IDX;\n"
    " ld.param.u32 %r26, [p_act_limit];\n"
    " setp.ge.u32 %p0, %r24, %r26;\n"
    " @%p0 ret;\n"
    " ld.param.u32 %r27, [p_act_cap];\n"
    " cvt.u64.u32 %rd34, %r27;\n"
    " mul.lo.u64 %rd34, %rd16, %rd34;\n"
    " cvt.u64.u32 %rd35, %r24;\n"
    " add.u64 %rd34, %rd34, %rd35;\n"
    " shl.b64 %rd34, %rd34, 2;\n"
    " add.u64 %rd33, %rd33, %rd34;\n"
    " ld.global.s32 %r3, [%rd33];\n"
    " setp.lt.s32 %p0, %r3, 0;\n"
    " @%p0 ret;\n"
    " bra BFROZEN_EXEC;\n"
    "BFROZEN_FULL_IDX:\n"
    " mov.u32 %r3, %r24;\n"
    " ld.param.u64 %rd18, [p_n_coords_b];\n"
    " add.u64 %rd18, %rd18, %rd17;\n"
    " ld.global.s32 %r4, [%rd18];\n"
    " setp.ge.u32 %p0, %r3, %r4;\n"
    " @%p0 ret;\n"
    "BFROZEN_EXEC:\n"
    " ld.param.u32 %r19, [p_n_stride];\n"
    " cvt.u64.u32 %rd19, %r19;\n"
    " cvt.u64.u32 %rd0, %r3;\n"
    " mul.lo.u64 %rd20, %rd16, %rd19;\n"
    " add.u64 %rd21, %rd20, %rd0;\n"
    " shl.b64 %rd1, %rd21, 2;\n"
    " setp.eq.u32 %p20, %r25, 0;\n"
    " @%p20 bra BFROZEN_DO_COPY;\n"
    " ld.param.u64 %rd11, [p_mot_slot];\n"
    " add.u64 %rd11, %rd11, %rd1;\n"
    " ld.global.s32 %r14, [%rd11];\n"
    " setp.lt.s32 %p10, %r14, 0;\n"
    " @%p10 ret;\n"
    " ld.param.u64 %rd10, [p_z_nxt];\n"
    " add.u64 %rd10, %rd10, %rd1;\n"
    " ld.global.f32 %f9, [%rd10];\n"
    " ld.param.u32 %r21, [p_n_mot];\n"
    " cvt.u64.u32 %rd25, %r21;\n"
    " mul.lo.u64 %rd25, %rd16, %rd25;\n"
    " cvt.u64.s32 %rd14, %r14;\n"
    " add.u64 %rd14, %rd25, %rd14;\n"
    " shl.b64 %rd14, %rd14, 2;\n"
    " add.u64 %rd14, %rd12, %rd14;\n"
    " st.global.f32 [%rd14], %f9;\n"
    " ret;\n"
    "BFROZEN_DO_COPY:\n"
    " ld.param.u64 %rd3, [p_z_cur];\n"
    " add.u64 %rd32, %rd3, %rd1;\n"
    " ld.global.f32 %f9, [%rd32];\n"
    " ld.param.u64 %rd10, [p_z_nxt];\n"
    " add.u64 %rd10, %rd10, %rd1;\n"
    " st.global.f32 [%rd10], %f9;\n"
    " ld.param.u64 %rd11, [p_mot_slot];\n"
    " add.u64 %rd11, %rd11, %rd1;\n"
    " ld.global.s32 %r14, [%rd11];\n"
    " setp.lt.s32 %p10, %r14, 0;\n"
    " @%p10 ret;\n"
    " ld.param.u64 %rd12, [p_out_mot];\n"
    " setp.eq.u64 %p11, %rd12, 0;\n"
    " @%p11 ret;\n"
    " ld.param.u32 %r21, [p_n_mot];\n"
    " cvt.u64.u32 %rd25, %r21;\n"
    " mul.lo.u64 %rd25, %rd16, %rd25;\n"
    " cvt.u64.s32 %rd14, %r14;\n"
    " add.u64 %rd14, %rd25, %rd14;\n"
    " shl.b64 %rd14, %rd14, 2;\n"
    " add.u64 %rd14, %rd12, %rd14;\n"
    " st.global.f32 [%rd14], %f9;\n"
    " ret;\n"
    "BNOT_FROZEN_EARLY:\n"
    " ld.param.u64 %rd33, [p_act_rows];\n"
    " setp.eq.u64 %p22, %rd33, 0;\n"
    " @%p22 bra BFULL_IDX;\n"
    " ld.param.u32 %r26, [p_act_limit];\n"
    " setp.ge.u32 %p0, %r24, %r26;\n"
    " @%p0 bra BWORK_REDUCE;\n"
    " ld.param.u32 %r27, [p_act_cap];\n"
    " cvt.u64.u32 %rd34, %r27;\n"
    " mul.lo.u64 %rd34, %rd16, %rd34;\n"
    " cvt.u64.u32 %rd35, %r24;\n"
    " add.u64 %rd34, %rd34, %rd35;\n"
    " shl.b64 %rd34, %rd34, 2;\n"
    " add.u64 %rd33, %rd33, %rd34;\n"
    " ld.global.s32 %r3, [%rd33];\n"
    " setp.lt.s32 %p0, %r3, 0;\n"
    " @%p0 bra BWORK_REDUCE;\n"
    " bra BHAVE_ROW;\n"
    "BFULL_IDX:\n"
    " mov.u32 %r3, %r24;\n"
    " ld.param.u64 %rd18, [p_n_coords_b];\n"
    " add.u64 %rd18, %rd18, %rd17;\n"
    " ld.global.s32 %r4, [%rd18];\n"
    " setp.ge.u32 %p0, %r3, %r4;\n"
    " @%p0 bra BWORK_REDUCE;\n"
    "BHAVE_ROW:\n"
    " ld.param.u32 %r19, [p_n_stride];\n"
    " cvt.u64.u32 %rd19, %r19;\n"
    " cvt.u64.u32 %rd0, %r3;\n"
    " mul.lo.u64 %rd20, %rd16, %rd19;\n"
    " add.u64 %rd21, %rd20, %rd0;\n"
    " shl.b64 %rd1, %rd21, 2;\n"
    " shl.b64 %rd22, %rd20, 2;\n"
    " add.u64 %rd23, %rd19, 1;\n"
    " mul.lo.u64 %rd23, %rd16, %rd23;\n"
    " add.u64 %rd23, %rd23, %rd0;\n"
    " shl.b64 %rd23, %rd23, 2;\n"
    " ld.param.u64 %rd2, [p_row_off];\n"
    " add.u64 %rd2, %rd2, %rd23;\n"
    " ld.global.s32 %r5, [%rd2];\n"
    " ld.global.s32 %r6, [%rd2+4];\n"
    " ld.param.u64 %rd3, [p_z_cur];\n"
    " add.u64 %rd3, %rd3, %rd22;\n"
    " ld.param.u64 %rd4, [p_edges];\n"
    " mov.f32 %f0, 0f00000000;\n"
    " mov.f32 %f1, 0f00000000;\n"
    "BEDGE_LOOP:\n"
    " setp.ge.s32 %p1, %r5, %r6;\n"
    " @%p1 bra BEDGE_DONE;\n"
    " cvt.u64.s32 %rd5, %r5;\n"
    " shl.b64 %rd5, %rd5, 4;\n"
    " add.u64 %rd5, %rd4, %rd5;\n"
    " ld.global.v4.b32 {%r7, %r8, %r9, %r10}, [%rd5];\n"
    " cvt.u64.s32 %rd6, %r7;\n"
    " shl.b64 %rd6, %rd6, 2;\n"
    " add.u64 %rd6, %rd3, %rd6;\n"
    " ld.global.f32 %f2, [%rd6];\n"
    " setp.lt.s32 %p2, %r8, 0;\n"
    " @%p2 bra BCHECK_P0;\n"
    " cvt.u64.s32 %rd6, %r8;\n"
    " shl.b64 %rd6, %rd6, 2;\n"
    " add.u64 %rd6, %rd3, %rd6;\n"
    " ld.global.f32 %f3, [%rd6];\n"
    " mul.rn.f32 %f2, %f2, %f3;\n"
    " setp.lt.s32 %p3, %r9, 0;\n"
    " @%p3 bra BCHECK_P0;\n"
    " cvt.u64.s32 %rd6, %r9;\n"
    " shl.b64 %rd6, %rd6, 2;\n"
    " add.u64 %rd6, %rd3, %rd6;\n"
    " ld.global.f32 %f3, [%rd6];\n"
    " mul.rn.f32 %f2, %f2, %f3;\n"
    "BCHECK_P0:\n"
    " setp.eq.f32 %p4, %f2, 0f00000000;\n"
    " @%p4 bra BEDGE_NEXT;\n"
    " and.b32 %r11, %r10, 15;\n"
    " sub.s32 %r11, %r11, 1;\n"
    " shr.s32 %r12, %r10, 4;\n"
    " cvt.rn.f32.s32 %f4, %r12;\n"
    " mul.rn.f32 %f5, %f4, %f2;\n"
    " setp.gt.s32 %p5, %r11, 0;\n"
    " @%p5 add.rn.f32 %f0, %f0, %f5;\n"
    " setp.lt.s32 %p6, %r11, 0;\n"
    " @%p6 sub.rn.f32 %f0, %f0, %f5;\n"
    " abs.f32 %f6, %f2;\n"
    " mul.rn.f32 %f7, %f4, %f6;\n"
    " add.rn.f32 %f1, %f1, %f7;\n"
    "BEDGE_NEXT:\n"
    " add.s32 %r5, %r5, 1;\n"
    " bra BEDGE_LOOP;\n"
    "BEDGE_DONE:\n"
    " ld.param.u64 %rd7, [p_sens_slot];\n"
    " add.u64 %rd7, %rd7, %rd1;\n"
    " ld.global.s32 %r13, [%rd7];\n"
    " mov.f32 %f8, 0f00000000;\n"
    " setp.lt.s32 %p7, %r13, 0;\n"
    " @%p7 bra BHAVE_UI;\n"
    " ld.param.u64 %rd8, [p_u_sens];\n"
    " setp.eq.u64 %p8, %rd8, 0;\n"
    " @%p8 bra BHAVE_UI;\n"
    " ld.param.u32 %r20, [p_n_sens];\n"
    " cvt.u64.u32 %rd24, %r20;\n"
    " mul.lo.u64 %rd24, %rd16, %rd24;\n"
    " cvt.u64.s32 %rd9, %r13;\n"
    " add.u64 %rd9, %rd24, %rd9;\n"
    " shl.b64 %rd9, %rd9, 2;\n"
    " add.u64 %rd9, %rd8, %rd9;\n"
    " ld.global.f32 %f8, [%rd9];\n"
    "BHAVE_UI:\n"
    " mov.f32 %f9, 0f00000000;\n"
    " setp.eq.f32 %p7, %f8, 0f00000000;\n"
    " setp.eq.f32 %p8, %f1, 0f00000000;\n"
    " and.pred %p9, %p7, %p8;\n"
    " @%p9 bra BSTORE_Y;\n"
    " ld.param.f32 %f14, [p_g];\n"
    " ld.param.f32 %f15, [p_gl];\n"
    " ld.param.f32 %f16, [p_tau];\n"
    " neg.f32 %f17, %f16;\n"
    " mul.rn.f32 %f10, %f0, %f14;\n"
    " add.rn.f32 %f10, %f8, %f10;\n"
    " mul.rn.f32 %f11, %f1, %f14;\n"
    " abs.f32 %f12, %f8;\n"
    " add.rn.f32 %f12, %f15, %f12;\n"
    " add.rn.f32 %f11, %f12, %f11;\n"
    " div.rn.f32 %f13, %f10, %f11;\n"
    " setp.gt.f32 %p10, %f13, %f16;\n"
    " @%p10 sub.rn.f32 %f9, %f13, %f16;\n"
    " @%p10 bra BSTORE_Y;\n"
    " setp.lt.f32 %p11, %f13, %f17;\n"
    " @%p11 add.rn.f32 %f9, %f13, %f16;\n"
    "BSTORE_Y:\n"
    " ld.param.u64 %rd10, [p_z_nxt];\n"
    " add.u64 %rd10, %rd10, %rd1;\n"
    " st.global.f32 [%rd10], %f9;\n"
    " setp.lt.f32 %p12, %f9, 0f00000000;\n"
    " @!%p12 bra BCHECK_MOT;\n"
    " ld.param.u64 %rd13, [p_neg_bits];\n"
    " setp.eq.u64 %p13, %rd13, 0;\n"
    " @%p13 bra BCHECK_MOT;\n"
    " add.u64 %rd13, %rd13, %rd17;\n"
    " mov.b32 %r15, %f9;\n"
    " and.b32 %r15, %r15, 2147483647;\n"
    " atom.global.max.u32 %r16, [%rd13], %r15;\n"
    "BCHECK_MOT:\n"
    " setp.ge.s32 %p14, %r13, 0;\n"
    " @%p14 bra BCHECK_MOT_OUT;\n"
    " ld.param.u64 %rd26, [p_work_q24];\n"
    " setp.eq.u64 %p15, %rd26, 0;\n"
    " @%p15 bra BCHECK_MOT_OUT;\n"
    " shl.b64 %rd27, %rd0, 2;\n"
    " add.u64 %rd27, %rd3, %rd27;\n"
    " ld.global.f32 %f18, [%rd27];\n"
    " sub.rn.f32 %f19, %f9, %f18;\n"
    " abs.f32 %f19, %f19;\n"
    " setp.eq.f32 %p16, %f19, 0f00000000;\n"
    " @%p16 bra BCHECK_MOT_OUT;\n"
    " mul.rn.f32 %f20, %f19, 0f4b800000;\n"
    " cvt.rni.u64.f32 %rd28, %f20;\n"
    "BCHECK_MOT_OUT:\n"
    " ld.param.u64 %rd11, [p_mot_slot];\n"
    " add.u64 %rd11, %rd11, %rd1;\n"
    " ld.global.s32 %r14, [%rd11];\n"
    " setp.lt.s32 %p10, %r14, 0;\n"
    " @%p10 bra BWORK_REDUCE;\n"
    " ld.param.u64 %rd12, [p_out_mot];\n"
    " setp.eq.u64 %p11, %rd12, 0;\n"
    " @%p11 bra BWORK_REDUCE;\n"
    " ld.param.u32 %r21, [p_n_mot];\n"
    " cvt.u64.u32 %rd25, %r21;\n"
    " mul.lo.u64 %rd25, %rd16, %rd25;\n"
    " cvt.u64.s32 %rd14, %r14;\n"
    " add.u64 %rd14, %rd25, %rd14;\n"
    " shl.b64 %rd14, %rd14, 2;\n"
    " add.u64 %rd14, %rd12, %rd14;\n"
    " st.global.f32 [%rd14], %f9;\n"
    "BWORK_REDUCE:\n"
    " ld.param.u64 %rd26, [p_work_q24];\n"
    " setp.eq.u64 %p15, %rd26, 0;\n"
    " @%p15 bra BDONE;\n"
    " cvt.u64.u32 %rd36, %r2;\n"
    " shl.b64 %rd36, %rd36, 3;\n"
    " mov.u64 %rd37, s_work;\n"
    " add.u64 %rd37, %rd37, %rd36;\n"
    " st.shared.u64 [%rd37], %rd28;\n"
    " bar.sync 0;\n"
    " setp.ge.u32 %p23, %r2, 128;\n"
    " @%p23 bra BRED_64;\n"
    " ld.shared.u64 %rd38, [%rd37+1024];\n"
    " add.u64 %rd28, %rd28, %rd38;\n"
    " st.shared.u64 [%rd37], %rd28;\n"
    "BRED_64:\n"
    " bar.sync 0;\n"
    " setp.ge.u32 %p23, %r2, 64;\n"
    " @%p23 bra BRED_32;\n"
    " ld.shared.u64 %rd38, [%rd37+512];\n"
    " add.u64 %rd28, %rd28, %rd38;\n"
    " st.shared.u64 [%rd37], %rd28;\n"
    "BRED_32:\n"
    " bar.sync 0;\n"
    " setp.ge.u32 %p23, %r2, 32;\n"
    " @%p23 bra BRED_16;\n"
    " ld.shared.u64 %rd38, [%rd37+256];\n"
    " add.u64 %rd28, %rd28, %rd38;\n"
    " st.shared.u64 [%rd37], %rd28;\n"
    "BRED_16:\n"
    " bar.sync 0;\n"
    " setp.ge.u32 %p23, %r2, 16;\n"
    " @%p23 bra BRED_8;\n"
    " ld.shared.u64 %rd38, [%rd37+128];\n"
    " add.u64 %rd28, %rd28, %rd38;\n"
    " st.shared.u64 [%rd37], %rd28;\n"
    "BRED_8:\n"
    " bar.sync 0;\n"
    " setp.ge.u32 %p23, %r2, 8;\n"
    " @%p23 bra BRED_4;\n"
    " ld.shared.u64 %rd38, [%rd37+64];\n"
    " add.u64 %rd28, %rd28, %rd38;\n"
    " st.shared.u64 [%rd37], %rd28;\n"
    "BRED_4:\n"
    " bar.sync 0;\n"
    " setp.ge.u32 %p23, %r2, 4;\n"
    " @%p23 bra BRED_2;\n"
    " ld.shared.u64 %rd38, [%rd37+32];\n"
    " add.u64 %rd28, %rd28, %rd38;\n"
    " st.shared.u64 [%rd37], %rd28;\n"
    "BRED_2:\n"
    " bar.sync 0;\n"
    " setp.ge.u32 %p23, %r2, 2;\n"
    " @%p23 bra BRED_1;\n"
    " ld.shared.u64 %rd38, [%rd37+16];\n"
    " add.u64 %rd28, %rd28, %rd38;\n"
    " st.shared.u64 [%rd37], %rd28;\n"
    "BRED_1:\n"
    " bar.sync 0;\n"
    " setp.ne.u32 %p23, %r2, 0;\n"
    " @%p23 bra BDONE;\n"
    " ld.shared.u64 %rd38, [%rd37+8];\n"
    " add.u64 %rd28, %rd28, %rd38;\n"
    " setp.eq.u64 %p17, %rd28, 0;\n"
    " @%p17 bra BDONE;\n"
    " shl.b64 %rd29, %rd16, 3;\n"
    " add.u64 %rd26, %rd26, %rd29;\n"
    " atom.global.add.u64 %rd30, [%rd26], %rd28;\n"
    "BDONE:\n"
    " ret;\n"
    "}\n\0"
).encode("ascii")


class _TheiaCudaDriver:
    """Singleton ctypes wrapper around `nvcuda.dll` / `libcuda.so.1` with cached primary contexts."""

    def __init__(self) -> None:
        if os.environ.get("CUDA_VISIBLE_DEVICES") == "-1":
            os.environ.pop("CUDA_VISIBLE_DEVICES", None)
        lib = ctypes.WinDLL("nvcuda.dll") if sys.platform == "win32" else ctypes.CDLL("libcuda.so.1")
        self.lib = lib
        P = ctypes.c_void_p
        I = ctypes.c_int
        UI = ctypes.c_uint32
        U8 = ctypes.c_uint8
        U64 = ctypes.c_uint64
        SZ = ctypes.c_size_t
        PP = ctypes.POINTER(P)

        def bind(name: str, argtypes: list[Any]) -> Any:
            fn = getattr(lib, name)
            fn.argtypes = argtypes
            fn.restype = I
            return fn

        self.cuInit = bind("cuInit", [UI])
        self.cuDeviceGetCount = bind("cuDeviceGetCount", [ctypes.POINTER(I)])
        self.cuDeviceGet = bind("cuDeviceGet", [ctypes.POINTER(I), I])
        self.cuDeviceGetName = bind("cuDeviceGetName", [ctypes.c_char_p, I, I])
        self.cuDevicePrimaryCtxRetain = bind("cuDevicePrimaryCtxRetain", [PP, I])
        self.cuCtxSetCurrent = bind("cuCtxSetCurrent", [P])
        self.cuCtxSynchronize = bind("cuCtxSynchronize", [])
        self.cuMemGetInfo = bind("cuMemGetInfo_v2", [ctypes.POINTER(SZ), ctypes.POINTER(SZ)])
        self.cuMemAlloc = bind("cuMemAlloc_v2", [ctypes.POINTER(U64), SZ])
        self.cuMemFree = bind("cuMemFree_v2", [U64])
        self.cuMemAllocHost = bind("cuMemAllocHost_v2", [PP, SZ])
        self.cuMemFreeHost = bind("cuMemFreeHost", [P])
        self.cuMemsetD8 = bind("cuMemsetD8_v2", [U64, U8, SZ])
        self.cuMemsetD32Async = bind("cuMemsetD32Async", [U64, UI, SZ, P])
        self.cuMemcpyHtoD = bind("cuMemcpyHtoD_v2", [U64, P, SZ])
        self.cuMemcpyDtoH = bind("cuMemcpyDtoH_v2", [P, U64, SZ])
        self.cuMemcpyHtoDAsync = bind("cuMemcpyHtoDAsync_v2", [U64, P, SZ, P])
        self.cuMemcpyDtoHAsync = bind("cuMemcpyDtoHAsync_v2", [P, U64, SZ, P])
        self.cuModuleLoadDataEx = bind("cuModuleLoadDataEx", [PP, P, UI, ctypes.POINTER(I), PP])
        self.cuModuleGetFunction = bind("cuModuleGetFunction", [PP, P, ctypes.c_char_p])
        self.cuStreamCreate = bind("cuStreamCreate", [PP, UI])
        self.cuStreamDestroy = bind("cuStreamDestroy_v2", [P])
        self.cuStreamSynchronize = bind("cuStreamSynchronize", [P])
        self.cuLaunchKernel = bind("cuLaunchKernel", [P, UI, UI, UI, UI, UI, UI, UI, P, PP, PP])

        rc = self.cuInit(0)
        theia_check(rc == 0, "CUDA-INIT", f"cuInit(0) failed with code {rc}")
        cnt = ctypes.c_int(0)
        rc = self.cuDeviceGetCount(ctypes.byref(cnt))
        theia_check(rc == 0 and cnt.value > 0, "CUDA-COUNT", f"No CUDA GPUs available (rc={rc}, count={cnt.value})")
        self.device_count = int(cnt.value)
        self._lock = threading.Lock()
        self._ctx_cache: dict[int, tuple[ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, str]] = {}

    def get_device_context_full(
        self, device_id: int
    ) -> tuple[ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, str]:
        dev_i = int(device_id)
        theia_check(0 <= dev_i < self.device_count, "CUDA-DEV", f"device_id={dev_i} outside 0..{self.device_count - 1}")
        with self._lock:
            cached = self._ctx_cache.get(dev_i)
            if cached is None:
                dev = ctypes.c_int(0)
                theia_check(
                    self.cuDeviceGet(ctypes.byref(dev), dev_i) == 0, "CUDA-DEVGET", f"cuDeviceGet({dev_i}) failed"
                )
                ctx = ctypes.c_void_p()
                theia_check(
                    self.cuDevicePrimaryCtxRetain(ctypes.byref(ctx), dev.value) == 0,
                    "CUDA-CTX",
                    f"cuDevicePrimaryCtxRetain({dev_i}) failed",
                )
                theia_check(self.cuCtxSetCurrent(ctx) == 0, "CUDA-SETCTX", "cuCtxSetCurrent failed")
                err_buf = ctypes.create_string_buffer(2048)
                opts = (ctypes.c_int * 2)(_CU_JIT_ERROR_LOG_BUFFER, _CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES)
                opt_vals = (ctypes.c_void_p * 2)(
                    ctypes.cast(err_buf, ctypes.c_void_p),
                    ctypes.c_void_p(2048),
                )
                mod = ctypes.c_void_p()
                ptx_buf = ctypes.create_string_buffer(_PTX_ONE_LAW_STEP)
                rc_m = self.cuModuleLoadDataEx(
                    ctypes.byref(mod), ctypes.cast(ptx_buf, ctypes.c_void_p), 2, opts, opt_vals
                )
                theia_check(
                    rc_m == 0,
                    "CUDA-PTX",
                    f"PTX JIT failed (rc={rc_m}): {err_buf.value.decode('utf-8', errors='replace')}",
                )
                fn_s = ctypes.c_void_p()
                rc_f = self.cuModuleGetFunction(ctypes.byref(fn_s), mod, b"kern_ol1_step")
                theia_check(rc_f == 0, "CUDA-FN", f"cuModuleGetFunction(kern_ol1_step) failed (rc={rc_f})")
                fn_b = ctypes.c_void_p()
                rc_fb = self.cuModuleGetFunction(ctypes.byref(fn_b), mod, b"kern_ol1_step_batched")
                theia_check(rc_fb == 0, "CUDA-FNB", f"cuModuleGetFunction(kern_ol1_step_batched) failed (rc={rc_fb})")
                name_buf = ctypes.create_string_buffer(128)
                self.cuDeviceGetName(name_buf, 128, dev.value)
                gname = name_buf.value.decode("utf-8", errors="replace")
                cached = (ctx, fn_s, fn_b, gname)
                self._ctx_cache[dev_i] = cached
        theia_check(self.cuCtxSetCurrent(cached[0]) == 0, "CUDA-SETCTX", "cuCtxSetCurrent failed")
        return cached

    def get_device_context(self, device_id: int) -> tuple[ctypes.c_void_p, ctypes.c_void_p, str]:
        ctx, fn_s, _fn_b, gname = self.get_device_context_full(device_id)
        return ctx, fn_s, gname

    def select_best_device(self) -> int:
        env_d = os.environ.get("ATLAS_CUDA_DEVICE", "").strip()
        if env_d:
            try:
                cand = int(env_d)
                if 0 <= cand < self.device_count:
                    return cand
            except ValueError:
                pass
        if self.device_count == 1:
            return 0
        best_dev = self.device_count - 1
        best_free = -1
        for d_i in range(self.device_count):
            try:
                self.get_device_context(d_i)
                fr = ctypes.c_size_t(0)
                tot = ctypes.c_size_t(0)
                if self.cuMemGetInfo(ctypes.byref(fr), ctypes.byref(tot)) == 0:
                    # Prefer higher-index idle GPU on ties (`>=`) so GPU #0 stays open for interactive display/peers
                    if int(fr.value) >= best_free:
                        best_free = int(fr.value)
                        best_dev = d_i
            except Exception:
                continue
        return best_dev


_DRV_SINGLETON: _TheiaCudaDriver | None = None
_DRV_PROBED: bool = False
_DRV_INIT_LOCK = threading.Lock()


def _get_driver() -> _TheiaCudaDriver | None:
    global _DRV_SINGLETON, _DRV_PROBED
    if _DRV_PROBED:
        return _DRV_SINGLETON
    with _DRV_INIT_LOCK:
        if _DRV_PROBED:
            return _DRV_SINGLETON
        try:
            _DRV_SINGLETON = _TheiaCudaDriver()
        except Exception:
            _DRV_SINGLETON = None
        _DRV_PROBED = True
        return _DRV_SINGLETON


def cuda_driver_available() -> bool:
    """Return `True` when an NVIDIA CUDA Driver GPU (`nvcuda.dll` / `libcuda.so.1`) is available."""
    return _get_driver() is not None


def cuda_device_count() -> int:
    """Return the number of NVIDIA CUDA Driver GPUs available on this host (`0` if unavailable)."""
    drv = _get_driver()
    return 0 if drv is None else int(drv.device_count)


class CircuitCudaStepper:
    """`0.0`-ULP Direct-PTX NVIDIA GPU stepper for any `TheiaCircuit`."""

    def __init__(
        self,
        csr_like: Any,
        *,
        device_id: int | None = None,
        g: np.float32 = G_F32,
        g_l: np.float32 = GL_F32,
        tau: np.float32 = TAU_F32,
    ) -> None:
        if hasattr(csr_like, "require_ptx_compatible") and callable(csr_like.require_ptx_compatible):
            csr_like.require_ptx_compatible()
            csr_like = csr_like.csr
        drv = _get_driver()
        if drv is None:
            theia_check(False, "CUDA-UNAVAILABLE", "No NVIDIA CUDA driver / GPU available")
            raise RuntimeError("Unreachable")
        self._drv = drv
        self.csr: TheiaCircuit = coerce_circuit(csr_like)
        self.g = F32(g)
        self.g_l = F32(g_l)
        self.tau = F32(tau)
        self.n_coords = int(self.csr.n_coords)
        self.n_edges = int(self.csr.edges.shape[0])
        self.sens_idx = np.asarray(self.csr.sens_idx, dtype=np.int32)
        self.mot_idx = np.asarray(self.csr.mot_idx, dtype=np.int32)
        self.n_sens = int(self.sens_idx.size)
        self.n_mot = int(self.mot_idx.size)

        self.device_id = drv.select_best_device() if device_id is None else int(device_id)
        self._ctx, self._fn_step, gname = drv.get_device_context(self.device_id)
        self.backend_name = f"{gname} (CUDA PTX GPU #{self.device_id})"
        self.using_gpu = True

        self._stream = ctypes.c_void_p()
        theia_check(drv.cuStreamCreate(ctypes.byref(self._stream), 1) == 0, "CUDA-STREAM", "cuStreamCreate failed")

        sens_slot = np.full(self.n_coords, -1, dtype=np.int32)
        for s_pos, c_id in enumerate(self.sens_idx):
            sens_slot[int(c_id)] = int(s_pos)
        mot_slot = np.full(self.n_coords, -1, dtype=np.int32)
        for m_pos, c_id in enumerate(self.mot_idx):
            mot_slot[int(c_id)] = int(m_pos)

        roff = np.ascontiguousarray(self.csr.row_off, dtype=np.int32)
        eds = np.ascontiguousarray(self.csr.edges, dtype=CIRCUIT_EDGE16_DTYPE)

        self._sz_z = self.n_coords * 4
        sz_roff = (self.n_coords + 1) * 4
        sz_eds = max(1, self.n_edges) * 16
        sz_slot = self.n_coords * 4
        self._sz_u = max(1, self.n_sens) * 4
        self._sz_m = max(1, self.n_mot) * 4

        self._ptrs: list[ctypes.c_uint64] = []

        def _alloc(nbytes: int) -> ctypes.c_uint64:
            ptr = ctypes.c_uint64(0)
            rc = drv.cuMemAlloc(ctypes.byref(ptr), nbytes)
            theia_check(rc == 0, "CUDA-ALLOC", f"cuMemAlloc({nbytes}) failed (rc={rc})")
            self._ptrs.append(ptr)
            return ptr

        self._d_z0 = _alloc(self._sz_z)
        self._d_z1 = _alloc(self._sz_z)
        self._d_roff = _alloc(sz_roff)
        self._d_eds = _alloc(sz_eds)
        self._d_sens_slot = _alloc(sz_slot)
        self._d_mot_slot = _alloc(sz_slot)
        self._d_u = _alloc(self._sz_u)
        self._d_mot = _alloc(self._sz_m)
        self._d_neg_bits = _alloc(4)
        self._d_work_q24 = _alloc(8)
        self.vram_bytes = 2 * self._sz_z + sz_roff + sz_eds + 2 * sz_slot + self._sz_u + self._sz_m + 12

        drv.cuMemsetD8(self._d_z0, 0, self._sz_z)
        drv.cuMemsetD8(self._d_z1, 0, self._sz_z)
        drv.cuMemsetD8(self._d_u, 0, self._sz_u)
        drv.cuMemsetD8(self._d_mot, 0, self._sz_m)
        drv.cuMemsetD8(self._d_neg_bits, 0, 4)
        drv.cuMemsetD8(self._d_work_q24, 0, 8)
        drv.cuMemcpyHtoD(self._d_roff, ctypes.c_void_p(roff.ctypes.data), sz_roff)
        if self.n_edges > 0:
            drv.cuMemcpyHtoD(self._d_eds, ctypes.c_void_p(eds.ctypes.data), self.n_edges * 16)
        drv.cuMemcpyHtoD(self._d_sens_slot, ctypes.c_void_p(sens_slot.ctypes.data), sz_slot)
        drv.cuMemcpyHtoD(self._d_mot_slot, ctypes.c_void_p(mot_slot.ctypes.data), sz_slot)
        drv.cuCtxSynchronize()

        self._cur = 0
        self.total_substeps = 0
        self._host_z_cache: np.ndarray | None = np.zeros(self.n_coords, dtype=np.float32)
        self._c_n = ctypes.c_uint32(self.n_coords)
        self._c_g = ctypes.c_float(float(self.g))
        self._c_gl = ctypes.c_float(float(self.g_l))
        self._c_tau = ctypes.c_float(float(self.tau))
        self._blk = 256
        self._grd = (self.n_coords + self._blk - 1) // self._blk

    def close(self) -> None:
        drv = getattr(self, "_drv", None)
        if drv is None:
            return
        ptrs = getattr(self, "_ptrs", [])
        if ptrs:
            try:
                drv.cuCtxSetCurrent(self._ctx)
                if self._stream.value:
                    drv.cuStreamSynchronize(self._stream)
                for p in ptrs:
                    if p.value:
                        drv.cuMemFree(p)
                        p.value = 0
                if self._stream.value:
                    drv.cuStreamDestroy(self._stream)
                    self._stream = ctypes.c_void_p()
            except Exception:
                pass
            self._ptrs = []

    def __del__(self) -> None:
        self.close()

    def __enter__(self) -> CircuitCudaStepper:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def _cur_ptr(self) -> ctypes.c_uint64:
        return self._d_z0 if self._cur == 0 else self._d_z1

    def _nxt_ptr(self) -> ctypes.c_uint64:
        return self._d_z1 if self._cur == 0 else self._d_z0

    def reset(self) -> None:
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        self._drv.cuMemsetD8(self._d_z0, 0, self._sz_z)
        self._drv.cuMemsetD8(self._d_z1, 0, self._sz_z)
        self._drv.cuMemsetD8(self._d_neg_bits, 0, 4)
        self._drv.cuMemsetD8(self._d_work_q24, 0, 8)
        self._drv.cuCtxSynchronize()
        self._cur = 0
        self.total_substeps = 0
        self._host_z_cache = np.zeros(self.n_coords, dtype=np.float32)

    def reset_work_q24(self) -> None:
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuMemsetD8(self._d_work_q24, 0, 8)

    @property
    def total_work_q24(self) -> int:
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        val = ctypes.c_uint64(0)
        self._drv.cuMemcpyDtoH(ctypes.byref(val), self._d_work_q24, 8)
        return int(val.value)

    @property
    def total_work_units(self) -> float:
        return float(self.total_work_q24) / WORK_Q24_SCALE_F64

    @property
    def min_observed_z(self) -> float:
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        bits = ctypes.c_uint32(0)
        self._drv.cuMemcpyDtoH(ctypes.byref(bits), self._d_neg_bits, 4)
        if bits.value == 0:
            return 0.0
        mag = struct.unpack("f", struct.pack("I", int(bits.value)))[0]
        return -float(mag)

    def write_state(self, z_in: np.ndarray | Sequence[float]) -> None:
        arr = np.ascontiguousarray(z_in, dtype=np.float32)
        theia_check(arr.shape == (self.n_coords,), "CUDA-ZSHAPE", f"Expected ({self.n_coords},), got {arr.shape}")
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        self._drv.cuMemcpyHtoD(self._cur_ptr(), ctypes.c_void_p(arr.ctypes.data), self._sz_z)
        self._host_z_cache = arr.copy()

    def read_state(self) -> np.ndarray:
        if self._host_z_cache is not None:
            return self._host_z_cache.copy()
        out = np.empty(self.n_coords, dtype=np.float32)
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        rc = self._drv.cuMemcpyDtoH(ctypes.c_void_p(out.ctypes.data), self._cur_ptr(), self._sz_z)
        theia_check(rc == 0, "CUDA-D2H", f"cuMemcpyDtoH failed (rc={rc})")
        self._host_z_cache = out
        return out.copy()

    def read_probes(self, indices: Sequence[int]) -> np.ndarray:
        z = self.read_state()
        return z[np.asarray(indices, dtype=np.int32)].copy()

    def step(self, u_sens: np.ndarray | Sequence[float] | None = None) -> np.ndarray:
        return self.step_n(1, u_sens)

    def step_n(
        self,
        n_substeps: int,
        u_sens: np.ndarray | Sequence[float] | None = None,
        *,
        record_trajectory: list[np.ndarray] | None = None,
        record_inputs: list[np.ndarray] | None = None,
    ) -> np.ndarray:
        n_st = int(n_substeps)
        theia_check(n_st >= 1, "CUDA-STEPS", f"n_substeps={n_st} < 1")
        self._drv.cuCtxSetCurrent(self._ctx)
        d_u_arg = ctypes.c_uint64(0)
        us_arr: np.ndarray | None = None
        if u_sens is not None and self.n_sens > 0:
            us_arr = np.ascontiguousarray(u_sens, dtype=np.float32)
            theia_check(us_arr.shape == (self.n_sens,), "CUDA-USHAPE", f"Expected ({self.n_sens},), got {us_arr.shape}")
            self._drv.cuMemcpyHtoDAsync(self._d_u, ctypes.c_void_p(us_arr.ctypes.data), self.n_sens * 4, self._stream)
            d_u_arg = ctypes.c_uint64(self._d_u.value)

        c_zero = ctypes.c_uint64(0)
        d_work_arg = ctypes.c_uint64(self._d_work_q24.value)
        for k in range(n_st):
            if record_inputs is not None and us_arr is not None:
                record_inputs.append(us_arr.copy())
            d_cur = ctypes.c_uint64(self._cur_ptr().value)
            d_nxt = ctypes.c_uint64(self._nxt_ptr().value)
            d_mot_arg = ctypes.c_uint64(self._d_mot.value) if (self.n_mot > 0 and k == n_st - 1) else c_zero
            params = (ctypes.c_void_p * 14)(
                ctypes.cast(ctypes.pointer(d_cur), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(d_nxt), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(self._d_roff), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(self._d_eds), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(self._d_sens_slot), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(self._d_mot_slot), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(d_u_arg), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(d_mot_arg), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(self._d_neg_bits), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(d_work_arg), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(self._c_n), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(self._c_g), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(self._c_gl), ctypes.c_void_p),
                ctypes.cast(ctypes.pointer(self._c_tau), ctypes.c_void_p),
            )
            rc = self._drv.cuLaunchKernel(
                self._fn_step,
                self._grd, 1, 1,
                self._blk, 1, 1,
                0,
                self._stream,
                params,
                None,
            )
            theia_check(rc == 0, "CUDA-LAUNCH", f"cuLaunchKernel failed (rc={rc})")
            self._cur = 1 - self._cur
            self.total_substeps += 1
            self._host_z_cache = None
            if record_trajectory is not None:
                record_trajectory.append(self.read_state())

        out_mot = np.zeros(self.n_mot, dtype=np.float32)
        if self.n_mot > 0:
            self._drv.cuMemcpyDtoHAsync(ctypes.c_void_p(out_mot.ctypes.data), self._d_mot, self.n_mot * 4, self._stream)
        self._drv.cuStreamSynchronize(self._stream)
        return out_mot


class BatchedCircuitCudaStepper:
    """`0.0`-ULP Direct-PTX Multi-Graph Batched GPU stepper executing `B` distinct `TheiaCircuit`
    topologies simultaneously in a single 2D kernel launch (`blockIdx.y = 0..B-1`), with reusable
    VRAM buffers across generations (`reload_graphs`) and per-candidate negative-cone tracking.
    """

    def __init__(
        self,
        csrs_like: Sequence[Any],
        *,
        device_id: int | None = None,
        g: np.float32 = G_F32,
        g_l: np.float32 = GL_F32,
        tau: np.float32 = TAU_F32,
    ) -> None:
        drv = _get_driver()
        if drv is None:
            theia_check(False, "CUDA-UNAVAILABLE", "No NVIDIA CUDA driver / GPU available")
            raise RuntimeError("Unreachable")
        self._drv = drv
        self.g = F32(g)
        self.g_l = F32(g_l)
        self.tau = F32(tau)
        self.device_id = drv.select_best_device() if device_id is None else int(device_id)
        self._ctx, _fn_s, self._fn_batch, gname = drv.get_device_context_full(self.device_id)
        self.backend_name = f"{gname} (CUDA Batched PTX GPU #{self.device_id})"
        self.using_gpu = True

        self._stream = ctypes.c_void_p()
        theia_check(drv.cuStreamCreate(ctypes.byref(self._stream), 1) == 0, "CUDA-STREAM", "cuStreamCreate failed")

        self._ptrs: list[ctypes.c_uint64] = []
        self._cap_b = 0
        self._cap_n = 0
        self._cap_edges = 0
        self._cap_sens = 0
        self._cap_mot = 0
        self.vram_bytes = 0

        self._d_z0 = ctypes.c_uint64(0)
        self._d_z1 = ctypes.c_uint64(0)
        self._d_roff = ctypes.c_uint64(0)
        self._d_eds = ctypes.c_uint64(0)
        self._d_ncoords = ctypes.c_uint64(0)
        self._d_sens_slot = ctypes.c_uint64(0)
        self._d_mot_slot = ctypes.c_uint64(0)
        self._d_u = ctypes.c_uint64(0)
        self._d_mot = ctypes.c_uint64(0)
        self._d_neg_bits = ctypes.c_uint64(0)
        self._d_work_q24 = ctypes.c_uint64(0)
        self._d_act_rows = ctypes.c_uint64(0)

        self.csrs: list[TheiaCircuit] = []
        self.batch_size = 0
        self.n_stride = 0
        self.n_sens = 0
        self.n_mot = 0
        self._n_coords_arr = np.zeros(0, dtype=np.int32)
        self._cur = 0
        self.total_substeps = 0
        self._blk = 256
        self._grd_x = 1
        self._full_grd_x = 1
        self._grd_comp_full_x = 1
        self._grd_comp_dyn_x = 1
        self._n_comp_cap = 1
        self._n_comp_dyn = 1
        self._dormant_mask = np.zeros((0, 0), dtype=bool)
        self._dormant_dirty_steps = 0
        self.active_n_stride = 1

        self._c_g = ctypes.c_float(float(self.g))
        self._c_gl = ctypes.c_float(float(self.g_l))
        self._c_tau = ctypes.c_float(float(self.tau))
        self._c_stride = ctypes.c_uint32(0)
        self._c_nsens = ctypes.c_uint32(0)
        self._c_nmot = ctypes.c_uint32(0)

        # Pre-bound reusable ctypes kernel-launch argument storage (`0` per-substep ctypes allocations)
        self._arg_d_cur = ctypes.c_uint64(0)
        self._arg_d_nxt = ctypes.c_uint64(0)
        self._arg_d_u = ctypes.c_uint64(0)
        self._arg_d_mot = ctypes.c_uint64(0)
        self._arg_d_work = ctypes.c_uint64(0)
        self._arg_d_frz = ctypes.c_uint64(0)
        self._arg_d_act_rows = ctypes.c_uint64(0)
        self._arg_c_act_cap = ctypes.c_uint32(0)
        self._arg_c_act_lim = ctypes.c_uint32(0)
        self._arg_c_even_frz = ctypes.c_uint32(0)
        self._batch_params = (ctypes.c_void_p * 22)(
            ctypes.cast(ctypes.pointer(self._arg_d_cur), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._arg_d_nxt), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._d_roff), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._d_eds), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._d_ncoords), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._d_sens_slot), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._d_mot_slot), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._arg_d_u), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._arg_d_mot), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._d_neg_bits), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._arg_d_work), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._arg_d_frz), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._arg_d_act_rows), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._arg_c_act_cap), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._arg_c_act_lim), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._arg_c_even_frz), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._c_stride), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._c_nsens), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._c_nmot), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._c_g), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._c_gl), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self._c_tau), ctypes.c_void_p),
        )

        self.reload_graphs(csrs_like)

    def _free_buffers(self) -> None:
        drv = getattr(self, "_drv", None)
        if drv is None or not self._ptrs:
            return
        drv.cuCtxSetCurrent(self._ctx)
        if self._stream.value:
            drv.cuStreamSynchronize(self._stream)
        for p in self._ptrs:
            if p.value:
                drv.cuMemFree(p)
                p.value = 0
        self._ptrs = []
        self.vram_bytes = 0

    def close(self) -> None:
        drv = getattr(self, "_drv", None)
        if drv is None:
            return
        try:
            self._free_buffers()
            if self._stream.value:
                drv.cuCtxSetCurrent(self._ctx)
                drv.cuStreamDestroy(self._stream)
                self._stream = ctypes.c_void_p()
        except Exception:
            pass

    def __del__(self) -> None:
        self.close()

    def __enter__(self) -> CircuitCudaStepper:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def reload_graphs(self, csrs_like: Sequence[Any]) -> None:
        """Pack & upload `B` distinct `TheiaCircuit` graphs into VRAM (reusing allocations whenever capacity suffices)."""
        theia_check(len(csrs_like) >= 1, "BATCH-EMPTY", "BatchedCircuitCudaStepper requires >= 1 graph")
        csrs = [coerce_circuit(c) for c in csrs_like]
        b_cnt = len(csrs)
        n_sens = int(csrs[0].sens_idx.size)
        n_mot = int(csrs[0].mot_idx.size)
        for b_i, c in enumerate(csrs):
            theia_check(
                int(c.sens_idx.size) == n_sens and int(c.mot_idx.size) == n_mot,
                "BATCH-SEAM-MISMATCH",
                f"Graph #{b_i} seam ({c.sens_idx.size}, {c.mot_idx.size}) != ({n_sens}, {n_mot})",
            )

        n_coords_arr = np.array([int(c.n_coords) for c in csrs], dtype=np.int32)
        n_stride = int(np.max(n_coords_arr))
        tot_edges = int(sum(int(c.edges.shape[0]) for c in csrs))

        drv = self._drv
        drv.cuCtxSetCurrent(self._ctx)
        drv.cuStreamSynchronize(self._stream)

        need_realloc = (
            b_cnt > self._cap_b
            or n_stride > self._cap_n
            or tot_edges > self._cap_edges
            or n_sens > self._cap_sens
            or n_mot > self._cap_mot
        )
        if need_realloc:
            self._free_buffers()
            self._cap_b = max(b_cnt, self._cap_b)
            self._cap_n = max(n_stride, self._cap_n)
            self._cap_edges = max(1, int(tot_edges * 1.25) + 64)
            self._cap_sens = max(1, n_sens)
            self._cap_mot = max(1, n_mot)

            def _alloc(nb: int) -> ctypes.c_uint64:
                ptr = ctypes.c_uint64(0)
                rc = drv.cuMemAlloc(ctypes.byref(ptr), nb)
                theia_check(rc == 0, "CUDA-ALLOC", f"cuMemAlloc({nb}) failed (rc={rc})")
                self._ptrs.append(ptr)
                self.vram_bytes += nb
                return ptr

            sz_z_cap = self._cap_b * self._cap_n * 4
            sz_roff_cap = self._cap_b * (self._cap_n + 1) * 4
            sz_eds_cap = self._cap_edges * 16
            self._d_z0 = _alloc(sz_z_cap)
            self._d_z1 = _alloc(sz_z_cap)
            self._d_roff = _alloc(sz_roff_cap)
            self._d_eds = _alloc(sz_eds_cap)
            self._d_ncoords = _alloc(self._cap_b * 4)
            self._d_sens_slot = _alloc(sz_z_cap)
            self._d_mot_slot = _alloc(sz_z_cap)
            self._d_u = _alloc(self._cap_b * self._cap_sens * 4)
            self._d_mot = _alloc(self._cap_b * self._cap_mot * 4)
            self._d_neg_bits = _alloc(self._cap_b * 4)
            self._d_work_q24 = _alloc(self._cap_b * 8)
            self._d_act_rows = _alloc(sz_z_cap)
            # Re-bind persistent device pointers inside `_batch_params` on reallocation
            self._batch_params[2] = ctypes.cast(ctypes.pointer(self._d_roff), ctypes.c_void_p)
            self._batch_params[3] = ctypes.cast(ctypes.pointer(self._d_eds), ctypes.c_void_p)
            self._batch_params[4] = ctypes.cast(ctypes.pointer(self._d_ncoords), ctypes.c_void_p)
            self._batch_params[5] = ctypes.cast(ctypes.pointer(self._d_sens_slot), ctypes.c_void_p)
            self._batch_params[6] = ctypes.cast(ctypes.pointer(self._d_mot_slot), ctypes.c_void_p)
            self._batch_params[9] = ctypes.cast(ctypes.pointer(self._d_neg_bits), ctypes.c_void_p)

        self.csrs = csrs
        self.batch_size = b_cnt
        self.n_stride = n_stride
        self.n_sens = n_sens
        self.n_mot = n_mot
        self._n_coords_arr = n_coords_arr

        roff_batched = np.zeros((b_cnt, n_stride + 1), dtype=np.int32)
        sens_slot = np.full((b_cnt, n_stride), -1, dtype=np.int32)
        mot_slot = np.full((b_cnt, n_stride), -1, dtype=np.int32)
        all_edges = np.empty(max(1, tot_edges), dtype=CIRCUIT_EDGE16_DTYPE)

        # Fast-path shared seam slot broadcast when all candidates share identical sensory/motor pin indices
        c0_s = np.asarray(csrs[0].sens_idx, dtype=np.int32)
        c0_m = np.asarray(csrs[0].mot_idx, dtype=np.int32)
        shared_seam = all(
            np.array_equal(c.sens_idx, c0_s) and np.array_equal(c.mot_idx, c0_m)
            for c in csrs[1:]
        )
        if shared_seam:
            if n_sens > 0:
                sens_slot[:, c0_s] = np.arange(n_sens, dtype=np.int32)[None, :]
            if n_mot > 0:
                mot_slot[:, c0_m] = np.arange(n_mot, dtype=np.int32)[None, :]

        edge_cursor = 0
        active_bound = 1
        if shared_seam:
            if n_sens > 0:
                active_bound = max(active_bound, int(np.max(c0_s)) + 1)
            if n_mot > 0:
                active_bound = max(active_bound, int(np.max(c0_m)) + 1)

        dyn_lists: list[np.ndarray] = []
        psens_lists: list[np.ndarray] = []
        dormant_mask = np.ones((b_cnt, n_stride), dtype=bool)

        for b_i, c in enumerate(csrs):
            nc = int(c.n_coords)
            ne = int(c.edges.shape[0])
            ro_c = np.asarray(c.row_off, dtype=np.int32)
            has_in = (ro_c[1:] - ro_c[:-1]) > 0
            roff_batched[b_i, : nc + 1] = ro_c + edge_cursor
            if nc < n_stride:
                roff_batched[b_i, nc + 1 :] = edge_cursor + ne
            if ne > 0:
                all_edges[edge_cursor : edge_cursor + ne] = c.edges
                nz_rows = np.flatnonzero(has_in)
                if nz_rows.size > 0:
                    active_bound = max(active_bound, int(nz_rows[-1]) + 1)
            edge_cursor += ne
            if not shared_seam:
                if n_sens > 0:
                    s_arr = np.asarray(c.sens_idx, dtype=np.int32)
                    sens_slot[b_i, s_arr] = np.arange(n_sens, dtype=np.int32)
                    active_bound = max(active_bound, int(np.max(s_arr)) + 1)
                if n_mot > 0:
                    m_arr = np.asarray(c.mot_idx, dtype=np.int32)
                    mot_slot[b_i, m_arr] = np.arange(n_mot, dtype=np.int32)
                    active_bound = max(active_bound, int(np.max(m_arr)) + 1)

            is_s = sens_slot[b_i, :nc] >= 0
            is_m = mot_slot[b_i, :nc] >= 0
            dyn_m = has_in | is_m
            psens_m = (~dyn_m) & is_s
            dyn_idx = np.flatnonzero(dyn_m).astype(np.int32)
            psens_idx = np.flatnonzero(psens_m).astype(np.int32)
            dyn_lists.append(dyn_idx)
            psens_lists.append(psens_idx)
            dormant_mask[b_i, :nc] = ~(dyn_m | psens_m)

        n_dyn_max = max(1, max((int(d.size) for d in dyn_lists), default=1))
        n_psens_max = max((int(p.size) for p in psens_lists), default=0)
        n_comp_cap = min(n_stride, n_dyn_max + n_psens_max)
        use_compact = n_comp_cap < n_stride
        if use_compact:
            act_rows = np.full((b_cnt, n_comp_cap), -1, dtype=np.int32)
            for b_i in range(b_cnt):
                d_b = dyn_lists[b_i]
                p_b = psens_lists[b_i]
                if d_b.size > 0:
                    act_rows[b_i, : d_b.size] = d_b
                if p_b.size > 0:
                    act_rows[b_i, n_dyn_max : n_dyn_max + p_b.size] = p_b
        else:
            # Even when `n_dyn + n_psens == n_stride` (0 dormant rows), separating `dyn` from `psens`
            # still skips pure sensory rows on substeps `k >= 2` whenever `n_psens_max >= 256`!
            if n_psens_max >= 256 and (n_dyn_max + n_psens_max) <= n_stride:
                n_comp_cap = n_dyn_max + n_psens_max
                act_rows = np.full((b_cnt, n_comp_cap), -1, dtype=np.int32)
                for b_i in range(b_cnt):
                    d_b = dyn_lists[b_i]
                    p_b = psens_lists[b_i]
                    if d_b.size > 0:
                        act_rows[b_i, : d_b.size] = d_b
                    if p_b.size > 0:
                        act_rows[b_i, n_dyn_max : n_dyn_max + p_b.size] = p_b
                use_compact = True
            else:
                act_rows = np.empty((0, 0), dtype=np.int32)

        sz_z_act = b_cnt * n_stride * 4
        drv.cuMemsetD8(self._d_z0, 0, sz_z_act)
        drv.cuMemsetD8(self._d_z1, 0, sz_z_act)
        drv.cuMemsetD8(self._d_u, 0, max(1, b_cnt * n_sens) * 4)
        drv.cuMemsetD8(self._d_mot, 0, max(1, b_cnt * n_mot) * 4)
        drv.cuMemsetD8(self._d_neg_bits, 0, b_cnt * 4)
        drv.cuMemsetD8(self._d_work_q24, 0, b_cnt * 8)

        drv.cuMemcpyHtoD(self._d_roff, ctypes.c_void_p(roff_batched.ctypes.data), b_cnt * (n_stride + 1) * 4)
        if tot_edges > 0:
            drv.cuMemcpyHtoD(self._d_eds, ctypes.c_void_p(all_edges.ctypes.data), tot_edges * 16)
        drv.cuMemcpyHtoD(self._d_ncoords, ctypes.c_void_p(n_coords_arr.ctypes.data), b_cnt * 4)
        drv.cuMemcpyHtoD(self._d_sens_slot, ctypes.c_void_p(sens_slot.ctypes.data), sz_z_act)
        drv.cuMemcpyHtoD(self._d_mot_slot, ctypes.c_void_p(mot_slot.ctypes.data), sz_z_act)
        if use_compact and act_rows.size > 0:
            drv.cuMemcpyHtoD(self._d_act_rows, ctypes.c_void_p(act_rows.ctypes.data), act_rows.nbytes)
        drv.cuCtxSynchronize()

        self._cur = 0
        self.total_substeps = 0
        self.active_n_stride = min(n_stride, max(1, active_bound))
        self._full_grd_x = (n_stride + self._blk - 1) // self._blk
        self._grd_x = (self.active_n_stride + self._blk - 1) // self._blk
        self._use_compact = bool(use_compact)
        self._n_comp_cap = int(n_comp_cap) if use_compact else int(n_stride)
        self._n_comp_dyn = int(n_dyn_max) if use_compact else int(n_stride)
        self._grd_comp_full_x = (max(1, self._n_comp_cap) + self._blk - 1) // self._blk
        self._grd_comp_dyn_x = (max(1, self._n_comp_dyn) + self._blk - 1) // self._blk
        self._dormant_mask = dormant_mask
        self._dormant_dirty_steps = 0
        self._c_stride.value = n_stride
        self._c_nsens.value = n_sens
        self._c_nmot.value = n_mot

    def _cur_ptr(self) -> ctypes.c_uint64:
        return self._d_z0 if self._cur == 0 else self._d_z1

    def _nxt_ptr(self) -> ctypes.c_uint64:
        return self._d_z1 if self._cur == 0 else self._d_z0

    def reset(self) -> None:
        sz_z_act = self.batch_size * self.n_stride * 4
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        self._drv.cuMemsetD8(self._d_z0, 0, sz_z_act)
        self._drv.cuMemsetD8(self._d_z1, 0, sz_z_act)
        self._drv.cuMemsetD8(self._d_neg_bits, 0, self.batch_size * 4)
        self._drv.cuMemsetD8(self._d_work_q24, 0, self.batch_size * 8)
        self._drv.cuStreamSynchronize(self._stream)
        self._cur = 0
        self.total_substeps = 0
        self._dormant_dirty_steps = 0
        self._grd_x = (self.active_n_stride + self._blk - 1) // self._blk

    def reset_work_q24(self) -> None:
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        self._drv.cuMemsetD8(self._d_work_q24, 0, self.batch_size * 8)
        self._drv.cuStreamSynchronize(self._stream)

    def read_work_q24_batch(self) -> np.ndarray:
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        out = np.zeros(self.batch_size, dtype=np.uint64)
        self._drv.cuMemcpyDtoH(ctypes.c_void_p(out.ctypes.data), self._d_work_q24, self.batch_size * 8)
        return out

    def read_work_units_batch(self) -> np.ndarray:
        return self.read_work_q24_batch().astype(np.float64) / WORK_Q24_SCALE_F64

    @property
    def min_observed_z_batch(self) -> np.ndarray:
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        raw = np.zeros(self.batch_size, dtype=np.uint32)
        self._drv.cuMemcpyDtoH(ctypes.c_void_p(raw.ctypes.data), self._d_neg_bits, self.batch_size * 4)
        out = np.zeros(self.batch_size, dtype=np.float64)
        nz = np.flatnonzero(raw != 0)
        for idx in nz:
            mag = struct.unpack("f", struct.pack("I", int(raw[idx])))[0]
            out[idx] = -float(mag)
        return out

    @property
    def min_observed_z(self) -> float:
        return float(np.min(self.min_observed_z_batch))

    def write_states(self, z_list: Sequence[np.ndarray]) -> None:
        theia_check(len(z_list) == self.batch_size, "BATCH-ZLEN", f"Expected {self.batch_size} states, got {len(z_list)}")
        buf = np.zeros((self.batch_size, self.n_stride), dtype=np.float32)
        for b_i, z_b in enumerate(z_list):
            nc = int(self._n_coords_arr[b_i])
            arr = np.asarray(z_b, dtype=np.float32)
            theia_check(arr.shape == (nc,), "BATCH-ZSHAPE", f"Graph #{b_i} expected ({nc},), got {arr.shape}")
            buf[b_i, :nc] = arr
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        sz_bytes = self.batch_size * self.n_stride * 4
        self._drv.cuMemcpyHtoD(self._cur_ptr(), ctypes.c_void_p(buf.ctypes.data), sz_bytes)
        self._drv.cuMemsetD8(self._nxt_ptr(), 0, sz_bytes)
        if self._dormant_mask.shape == buf.shape and bool(np.any(buf[self._dormant_mask] != 0.0)):
            self._dormant_dirty_steps = 2
        else:
            self._dormant_dirty_steps = 0
        self._grd_x = self._full_grd_x

    def read_state(self, batch_idx: int) -> np.ndarray:
        b_i = int(batch_idx)
        theia_check(0 <= b_i < self.batch_size, "BATCH-IDX", f"batch_idx={b_i} outside 0..{self.batch_size - 1}")
        nc = int(self._n_coords_arr[b_i])
        out = np.empty(nc, dtype=np.float32)
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        src_ptr = ctypes.c_uint64(self._cur_ptr().value + b_i * self.n_stride * 4)
        rc = self._drv.cuMemcpyDtoH(ctypes.c_void_p(out.ctypes.data), src_ptr, nc * 4)
        theia_check(rc == 0, "CUDA-D2H", f"cuMemcpyDtoH failed (rc={rc})")
        return out

    def read_states(self) -> list[np.ndarray]:
        buf = np.empty((self.batch_size, self.n_stride), dtype=np.float32)
        self._drv.cuCtxSetCurrent(self._ctx)
        self._drv.cuStreamSynchronize(self._stream)
        rc = self._drv.cuMemcpyDtoH(
            ctypes.c_void_p(buf.ctypes.data), self._cur_ptr(), self.batch_size * self.n_stride * 4
        )
        theia_check(rc == 0, "CUDA-D2H", f"cuMemcpyDtoH failed (rc={rc})")
        return [buf[b_i, : int(self._n_coords_arr[b_i])].copy() for b_i in range(self.batch_size)]

    def step(self, u_sens_batch: np.ndarray | None = None) -> np.ndarray:
        return self.step_n(1, u_sens_batch)

    def launch_step_n_from_device_u(
        self,
        n_substeps: int,
        *,
        track_work: bool = True,
        d_freeze_u8: ctypes.c_uint64 | None = None,
    ) -> None:
        """Enqueue `n_substeps` batched Cost-and-Strain kernel launches onto `self._stream` consuming `self._d_u`
        already in VRAM and populating `self._d_mot` on the final substep (`0` H2D/D2H, `0` sync).
        When `track_work=True`, accumulates exact `Q8.24` (`uint64`) internal `|z_next - z_cur|` transition
        work into `self._d_work_q24[0..B-1]`. When `d_freeze_u8` is provided, slots with `freeze[b] != 0`
        copy `z_cur -> z_nxt` verbatim with `0` edge reads and `0` work added.
        """
        n_st = int(n_substeps)
        theia_check(n_st >= 1, "CUDA-STEPS", f"n_substeps={n_st} < 1")
        self._arg_d_u.value = self._d_u.value if self.n_sens > 0 else 0
        self._arg_d_work.value = self._d_work_q24.value if track_work else 0
        self._arg_d_frz.value = d_freeze_u8.value if d_freeze_u8 is not None else 0
        self._arg_c_even_frz.value = 1 if (d_freeze_u8 is not None and (n_st & 1) == 0) else 0
        mot_ptr_val = self._d_mot.value if self.n_mot > 0 else 0

        for k in range(n_st):
            self._arg_d_cur.value = self._cur_ptr().value
            self._arg_d_nxt.value = self._nxt_ptr().value
            self._arg_d_mot.value = mot_ptr_val if (k == n_st - 1) else 0

            if self._dormant_dirty_steps > 0 or not self._use_compact:
                self._arg_d_act_rows.value = 0
                self._arg_c_act_cap.value = 0
                self._arg_c_act_lim.value = 0
                grd_x = self._full_grd_x if self._dormant_dirty_steps > 0 else self._grd_x
                if self._dormant_dirty_steps > 0:
                    self._dormant_dirty_steps -= 1
            else:
                self._arg_d_act_rows.value = self._d_act_rows.value
                self._arg_c_act_cap.value = self._n_comp_cap
                if k < 2:
                    self._arg_c_act_lim.value = self._n_comp_cap
                    grd_x = self._grd_comp_full_x
                else:
                    self._arg_c_act_lim.value = self._n_comp_dyn
                    grd_x = self._grd_comp_dyn_x

            rc = self._drv.cuLaunchKernel(
                self._fn_batch,
                grd_x,
                self.batch_size,
                1,
                self._blk,
                1,
                1,
                0,
                self._stream,
                self._batch_params,
                None,
            )
            theia_check(rc == 0, "CUDA-LAUNCH-BATCH", f"cuLaunchKernel(batched) failed (rc={rc})")
            self._cur = 1 - self._cur
            self.total_substeps += 1

    def step_n(self, n_substeps: int, u_sens_batch: np.ndarray | None = None) -> np.ndarray:
        n_st = int(n_substeps)
        theia_check(n_st >= 1, "CUDA-STEPS", f"n_substeps={n_st} < 1")
        self._drv.cuCtxSetCurrent(self._ctx)

        if u_sens_batch is not None and self.n_sens > 0:
            us_arr = np.ascontiguousarray(u_sens_batch, dtype=np.float32)
            theia_check(
                us_arr.shape == (self.batch_size, self.n_sens),
                "BATCH-USHAPE",
                f"Expected ({self.batch_size}, {self.n_sens}), got {us_arr.shape}",
            )
            self._drv.cuMemcpyHtoDAsync(
                self._d_u, ctypes.c_void_p(us_arr.ctypes.data), self.batch_size * self.n_sens * 4, self._stream
            )
        elif self.n_sens > 0:
            self._drv.cuMemsetD8(self._d_u, 0, self.batch_size * self.n_sens * 4)

        self.launch_step_n_from_device_u(n_st)

        out_mot = np.zeros((self.batch_size, self.n_mot), dtype=np.float32)
        if self.n_mot > 0:
            self._drv.cuMemcpyDtoHAsync(
                ctypes.c_void_p(out_mot.ctypes.data), self._d_mot, self.batch_size * self.n_mot * 4, self._stream
            )
        self._drv.cuStreamSynchronize(self._stream)
        return out_mot
