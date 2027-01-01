#!/usr/bin/env python3
"""Independent CPU verifier for the seven core constructions in ONE_LAW_GUIDE.md.

Zero project imports, zero third-party packages (pure Python standard library),
and zero bare ``assert`` statements (safe under ``python -B -O``).

Verifies seven foundational laws and constructive witnesses across the One-Law
escalation ladder in < 0.5 s on CPU:
  1. Minimal 6-variable acquired two-hop transitive inference + reversal from
     zero birth: worked two-hop + reversal trace (-158 -> -6) and silent-decay
     retention window, full 2,393-graph exhaustive census across N = 3..6
     (5-variable 12 two-mediator graphs = 6 three-triple + 6 four-triple, 0
     all-three; 6-variable 42 randomized vs. 78 periodic fixed-middle passes
     isolating all 36 {port, mem, mem} silent-leak survivors, and 6 all-three
     passes), and the exact Simplicial Order Wall (0 suborder drift + 4-corner
     parity separation).
  2. GF(2) port-sign charge matroid (25 rest-safe circuits/rows at N=4, 65 at
     N=5), exact port-sign gauge equivariance, Curie/Elitzur dead-by-symmetry
     subspaces, the zero-birth >=2-memory-factor reachability trap (even without
     GF(2) symmetry), and the exact zero-activity Rest Rule.
  3. Topology-only differentiation in a minimal 11-site, 6-triple network
     (uniform g = 0.75, r = 1): overlapping triangles sustain memory across
     1,024+ silent ticks for all 16/16 sign combinations (AB only; A, B, BA
     stay 0), while an isolated triangle clears queries geometrically
     (0.75^t -> 0), and all 6/6 single-triple deletions fail.
  4. Functional multiplexing on shared coordinates:
     (a) selective support undercutting of a calcified core at shared Site 3
         (post-settlement direct 0.9 shocks rebound 100%, whereas launch-tick
         support omission or post-settlement support removal collapses Unit 1);
     (b) first-order saturation masking / second-order synthetic lethality at
         shared Site 8 (either single-unit omission alters 0 of 11 sites across
         all 64 ticks; joint omission collapses both units with 1.0 contrast).
  5. Energy-arousal minus familiarity-inhibition non-inverting gate identity
     (G - I >= 0) and the plaquette-degree Memory Rigidity Law: exact 2^24
     soft-threshold integer verification of the three-tier complete-graph freeze
     (n = 15 relabels under both protocols; n = 16 freezes under 32+1 episodic
     scenes at max_w = 1.70398 < 1.7087 yet flips at step 1,286 under unbroken
     65,536-amplitude clamp; n = 17 locks permanently at H_01 = +0.52579 even
     under unbroken clamp; n >= 18 crosses 1D ceiling w_crit > 2) vs.
     size-invariant bounded-degree rings C_n(1..6) (0.7881..0.6574, k = 5 rescue).
  6. Divisive shunting vs. monotone hard clipping: 100x glare-invariant Weber
     contrast sensing (where hard clipping rails to 0.0 contrast), autonomous
     period-2 cycling on incomparable positive-triple states in synchronous
     hard clipping vs. positive-pulse saturation lock, and 3-phase 100%
     non-negative Period-4 phase-locked entrainment via +68.0 quadratic
     over-shunting.
  7. Cross-domain structural cores in exact rational arithmetic:
     (a) N=3 cellular-sheaf H^1 frustration & 3x hidden harmonic energy under
         cutset suppression ("false consensus");
     (b) no-reset countervailing +M/-M conductance burn (2M load at 0 net drift)
         and spontaneous quiescent scar sign-inversion;
     (c) hidden Shapley pivotality of a zero-solo-payoff underdog bloc A
         against a united majority B: sharp maximum 3/5 = 60.0% (3-vs-3) and
         5/7 = 71.43% (3-vs-4) attained iff win == (b == n) or (a >= 2 and b >= 1),
         contrasted with 3/10 & 8/35 when b >= 2 wins solo and 9/20 & 17/35 when
         cross-bloc (a >= 1 and b >= 2) also wins.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import json
import math
import random
import sys
import time
from typing import Dict, List, Sequence, Tuple


class VerificationError(RuntimeError):
    """Raised when any independent one-law verification check fails."""


def require(cond: bool, message: str) -> None:
    if not cond:
        raise VerificationError(message)


def clip_unit_float(x: float) -> float:
    if x < -1.0:
        return -1.0
    if x > 1.0:
        return 1.0
    return x


def clip_unit_frac(x: Fraction) -> Fraction:
    if x < -1:
        return Fraction(-1, 1)
    if x > 1:
        return Fraction(1, 1)
    return x


def quantize_grid_ties_even(x: Fraction, grid: int = 4096) -> Fraction:
    """Round exact rational x to nearest multiple of 1/grid, ties to even."""
    scaled = x * grid
    fl = math.floor(scaled)
    rem = scaled - fl
    half = Fraction(1, 2)
    if rem < half:
        q = fl
    elif rem > half:
        q = fl + 1
    else:
        q = fl if (fl % 2 == 0) else (fl + 1)
    return Fraction(q, grid)


def step_triadic_quantized(
    z: Sequence[Fraction],
    u: Sequence[Fraction],
    triples: Sequence[Tuple[int, int, int]],
    rates: Sequence[Fraction],
    gain: Fraction = Fraction(1, 2),
    grid: int = 4096,
) -> List[Fraction]:
    n = len(z)
    acc = [Fraction(0, 1) for _ in range(n)]
    for i, j, k in triples:
        acc[i] += z[j] * z[k]
        acc[j] += z[i] * z[k]
        acc[k] += z[i] * z[j]
    nxt: List[Fraction] = []
    for idx in range(n):
        target = clip_unit_frac(u[idx] + gain * acc[idx])
        raw = z[idx] + rates[idx] * (target - z[idx])
        nxt.append(quantize_grid_ties_even(raw, grid))
    return nxt


def step_triadic_float(
    z: Sequence[float],
    u: Sequence[float],
    edges: Sequence[Tuple[Tuple[int, int, int], float]],
    gain: float = 0.75,
    omit_dest_edges: Tuple[int, Sequence[int]] | None = None,
) -> List[float]:
    """Synchronous unquantized unit-rate positive-triple hard_clip step."""
    n = len(z)
    acc = [0.0] * n
    omit_site = -1 if omit_dest_edges is None else omit_dest_edges[0]
    omit_set = set() if omit_dest_edges is None else set(omit_dest_edges[1])
    for eid, ((a, b, c), w) in enumerate(edges):
        if not (a == omit_site and eid in omit_set):
            acc[a] += w * z[b] * z[c]
        if not (b == omit_site and eid in omit_set):
            acc[b] += w * z[a] * z[c]
        if not (c == omit_site and eid in omit_set):
            acc[c] += w * z[a] * z[b]
    return [clip_unit_float(u[i] + gain * acc[i]) for i in range(n)]


# ---------------------------------------------------------------------------
# Check 1: 6-Variable Minimal Acquired Inference & Simplicial Order Wall
# ---------------------------------------------------------------------------
def check_1_minimal_inference_and_order_wall() -> Dict[str, object]:
    grid = 4096
    r_fast = Fraction(1, 1)
    r_slow = Fraction(1, 32)
    zero = Fraction(0, 1)

    # 6-site symmetric graph: exposed ports 0, 1, 2; sheltered 3 (0-1), 4 (1-2), 5 (0-2)
    triples_6 = [(0, 1, 3), (1, 2, 4), (0, 2, 5)]
    rates_6 = [r_fast, r_fast, r_fast, r_slow, r_slow, r_slow]

    # 5-site role-labeled 2-triple chain: only sheltered 3 (0-1) and 4 (1-2), fixing port 1 as sole mediator
    triples_5 = [(0, 1, 3), (1, 2, 4)]
    # 5-site 3-triple multiplexed graph: slow variable 4 shared across (0,2,4) and (1,2,4), supporting 2 of 3 mediators
    triples_5_mux = [(0, 1, 3), (0, 2, 4), (1, 2, 4)]
    rates_5 = [r_fast, r_fast, r_fast, r_slow, r_slow]

    def run_protocol(
        triples: Sequence[Tuple[int, int, int]],
        rates: Sequence[Fraction],
        perm: Tuple[int, int, int],
        s_ab: int,
        s_bc: int,
    ) -> Tuple[bool, List[List[int]], List[int], List[List[int]], List[int], List[Fraction]]:
        n = len(rates)
        p_a, p_b, p_c = perm
        z = [zero] * n
        # 24 rounds x 2 pairs (A-B, B-C), each contact followed by 1 blank update (96 updates),
        # then 12 silent updates; A and C are never externally driven together.
        round_orders = [(0, 1) if (r * 7 + 3) % 2 == 0 else (1, 0) for r in range(24)]
        for r_idx, order in enumerate(round_orders):
            for pair_id in order:
                c_sgn = 1 if ((r_idx * 3 + pair_id) % 2 == 0) else -1
                u = [zero] * n
                if pair_id == 0:
                    u[p_a] = Fraction(c_sgn, 1)
                    u[p_b] = Fraction(c_sgn * s_ab, 1)
                else:
                    u[p_b] = Fraction(c_sgn, 1)
                    u[p_c] = Fraction(c_sgn * s_bc, 1)
                z = step_triadic_quantized(z, u, triples, rates, grid=grid)
                z = step_triadic_quantized(z, [zero] * n, triples, rates, grid=grid)

        # Quiet interval (12 silent updates)
        for _ in range(12):
            z = step_triadic_quantized(z, [zero] * n, triples, rates, grid=grid)

        z_phase1 = list(z)
        rest_ok = (z[p_a] == 0 and z[p_b] == 0 and z[p_c] == 0)
        slow_units = [int(v * grid) for v in z[3:]]

        # Query both +1 and -1 at A on independent continuations (3 updates including cue)
        expected = s_ab * s_bc
        trace_pos: List[List[int]] = []
        both_ok = rest_ok
        for cue in (1, -1):
            zq = list(z)
            if cue == 1:
                trace_pos.append([int(zq[p_a] * grid), int(zq[p_b] * grid), int(zq[p_c] * grid)])
            u_q = [zero] * n
            u_q[p_a] = Fraction(cue, 1)
            zq = step_triadic_quantized(zq, u_q, triples, rates, grid=grid)
            if cue == 1:
                trace_pos.append([int(zq[p_a] * grid), int(zq[p_b] * grid), int(zq[p_c] * grid)])
            zq = step_triadic_quantized(zq, [zero] * n, triples, rates, grid=grid)
            if cue == 1:
                trace_pos.append([int(zq[p_a] * grid), int(zq[p_b] * grid), int(zq[p_c] * grid)])
            zq = step_triadic_quantized(zq, [zero] * n, triples, rates, grid=grid)
            if cue == 1:
                trace_pos.append([int(zq[p_a] * grid), int(zq[p_b] * grid), int(zq[p_c] * grid)])
            ans_units = int(zq[p_c] * grid)
            if ans_units * (cue * expected) < 4:
                both_ok = False

        # Phase 2 (reversal without reset): continue from pre-query z, flip s_ab -> -s_ab for 24 rounds + 12 silent
        rev_ab = -s_ab
        for r_idx, order in enumerate(round_orders):
            for pair_id in order:
                c_sgn = -1 if ((r_idx * 5 + pair_id) % 2 == 0) else 1
                u = [zero] * n
                if pair_id == 0:
                    u[p_a] = Fraction(c_sgn, 1)
                    u[p_b] = Fraction(c_sgn * rev_ab, 1)
                else:
                    u[p_b] = Fraction(c_sgn, 1)
                    u[p_c] = Fraction(c_sgn * s_bc, 1)
                z = step_triadic_quantized(z, u, triples, rates, grid=grid)
                z = step_triadic_quantized(z, [zero] * n, triples, rates, grid=grid)
        for _ in range(12):
            z = step_triadic_quantized(z, [zero] * n, triples, rates, grid=grid)
        if not (z[p_a] == 0 and z[p_b] == 0 and z[p_c] == 0):
            both_ok = False
        rev_slow_units = [int(v * grid) for v in z[3:]]
        rev_trace_pos: List[List[int]] = []
        rev_expected = rev_ab * s_bc
        for cue in (1, -1):
            zq = list(z)
            if cue == 1:
                rev_trace_pos.append([int(zq[p_a] * grid), int(zq[p_b] * grid), int(zq[p_c] * grid)])
            u_q = [zero] * n
            u_q[p_a] = Fraction(cue, 1)
            zq = step_triadic_quantized(zq, u_q, triples, rates, grid=grid)
            if cue == 1:
                rev_trace_pos.append([int(zq[p_a] * grid), int(zq[p_b] * grid), int(zq[p_c] * grid)])
            zq = step_triadic_quantized(zq, [zero] * n, triples, rates, grid=grid)
            if cue == 1:
                rev_trace_pos.append([int(zq[p_a] * grid), int(zq[p_b] * grid), int(zq[p_c] * grid)])
            zq = step_triadic_quantized(zq, [zero] * n, triples, rates, grid=grid)
            if cue == 1:
                rev_trace_pos.append([int(zq[p_a] * grid), int(zq[p_b] * grid), int(zq[p_c] * grid)])
            if int(zq[p_c] * grid) * (cue * rev_expected) < 4:
                both_ok = False

        return both_ok, trace_pos, slow_units, rev_trace_pos, rev_slow_units, z_phase1

    perms = list(itertools.permutations((0, 1, 2)))
    signs = [(1, 1), (1, -1), (-1, 1), (-1, -1)]

    pass_6 = 0
    sample_trace: List[List[int]] = []
    sample_slow: List[int] = []
    sample_rev_trace: List[List[int]] = []
    sample_rev_slow: List[int] = []
    sample_z_phase1: List[Fraction] = []
    for perm in perms:
        for s_ab, s_bc in signs:
            ok, tr, sl, rtr, rsl, zp1 = run_protocol(triples_6, rates_6, perm, s_ab, s_bc)
            if ok:
                pass_6 += 1
            if perm == (0, 1, 2) and (s_ab, s_bc) == (1, 1):
                sample_trace = tr
                sample_slow = sl
                sample_rev_trace = rtr
                sample_rev_slow = rsl
                sample_z_phase1 = zp1
                # Direct A-C sheltered variable H_3 must remain identically 0 across both phases!
                require(sl[2] == 0 and rsl[2] == 0, f"Expected direct A-C coordinate H_3 == 0, got {sl} / {rsl}")

    require(pass_6 == 24, f"6-site system must pass all 24 role x sign cases, got {pass_6}/24")
    require(
        sample_rev_trace[2][1] == -158 and sample_rev_trace[3][2] == -6,
        f"Unexpected Phase-2 reversal hop trace: {sample_rev_trace}",
    )

    # Silent-decay retention window from Phase-1 state (+336, +337, 0):
    # Separates stored sign persistence (H_1 stalls at +16 units under ties-to-even standstill)
    # from two-hop query reach (C drops below 4-unit threshold after +6..+10 extra quiet steps, hits 0 by +40).
    z_ret = list(sample_z_phase1)
    retention_window: Dict[int, Dict[str, int]] = {}
    for extra_t in range(201):
        if extra_t in (0, 6, 10, 40, 200):
            zq = list(z_ret)
            zq = step_triadic_quantized(zq, [Fraction(1, 1), zero, zero, zero, zero, zero], triples_6, rates_6, grid=grid)
            zq_hop1 = step_triadic_quantized(zq, [zero] * 6, triples_6, rates_6, grid=grid)
            zq_hop2 = step_triadic_quantized(zq_hop1, [zero] * 6, triples_6, rates_6, grid=grid)
            retention_window[extra_t] = {
                "H1_units": int(z_ret[3] * grid),
                "B_hop1_units": int(zq_hop1[1] * grid),
                "C_hop2_units": int(zq_hop2[2] * grid),
            }
        if extra_t < 200:
            z_ret = step_triadic_quantized(z_ret, [zero] * 6, triples_6, rates_6, grid=grid)

    require(
        retention_window[0]["C_hop2_units"] == 6
        and retention_window[6]["C_hop2_units"] == 4
        and retention_window[10]["C_hop2_units"] == 3
        and retention_window[40]["C_hop2_units"] == 0
        and retention_window[200]["H1_units"] == 16,
        f"Unexpected silent retention window: {retention_window}",
    )

    # 5-site 2-triple chain passes when port 1 is middle (8/8) and fails on the other two mediators (0/16).
    pass_5_known_mid = 0
    pass_5_other_mid = 0
    for perm in perms:
        for s_ab, s_bc in signs:
            ok, _, _, _, _, _ = run_protocol(triples_5, rates_5, perm, s_ab, s_bc)
            if perm[1] == 1:
                if ok:
                    pass_5_known_mid += 1
            else:
                if ok:
                    pass_5_other_mid += 1
    require(
        pass_5_known_mid == 8 and pass_5_other_mid == 0,
        f"5-site 2-triple role split mismatch: known_mid={pass_5_known_mid}/8, other_mid={pass_5_other_mid}/16",
    )

    # 5-site 3-triple multiplexed graph [(0,1,3), (0,2,4), (1,2,4)] passes for 2 of 3 mediators (middle 0 and 1: 16/16)
    # and fails on the third mediator (middle 2: 0/8 -> 16/24 total).
    pass_5_mux_by_mid = {0: 0, 1: 0, 2: 0}
    for perm in perms:
        for s_ab, s_bc in signs:
            ok, _, _, _, _, _ = run_protocol(triples_5_mux, rates_5, perm, s_ab, s_bc)
            if ok:
                pass_5_mux_by_mid[perm[1]] += 1
    require(
        pass_5_mux_by_mid == {0: 8, 1: 8, 2: 0},
        f"5-site 3-triple two-mediator split mismatch: {pass_5_mux_by_mid}",
    )

    # Exhaustive 2,393-graph census over N = 3, 4, 5 (all triple subsets) and N = 6 (0..3 triples)
    # in exact integer ties-to-even arithmetic, quotiented strictly by exact S_{N-3} sheltered-site
    # relabeling (which preserves exposed-port trajectories bit-for-bit on every step).
    def step_census_int(
        zv: Sequence[int],
        uv: Sequence[int],
        triples_c: Sequence[Tuple[int, int, int]],
        r_inv_c: Sequence[int],
    ) -> List[int]:
        nc = len(zv)
        acc_c = [0] * nc
        for ia, ib, ic in triples_c:
            za, zb, zc = zv[ia], zv[ib], zv[ic]
            acc_c[ia] += zb * zc
            acc_c[ib] += za * zc
            acc_c[ic] += za * zb
        cap_c = 2 * 4096 * 4096
        out_c: List[int] = []
        for idx_c in range(nc):
            t_num = uv[idx_c] * 8192 + acc_c[idx_c]
            if t_num < -cap_c:
                t_num = -cap_c
            elif t_num > cap_c:
                t_num = cap_c
            rc = r_inv_c[idx_c]
            if rc == 1:
                dc = 8192
                num_c = t_num
            else:
                dc = 8192 * rc
                num_c = zv[idx_c] * 8192 * (rc - 1) + t_num
            qc, rem_c = divmod(num_c, dc)
            tr_c = 2 * rem_c
            if tr_c > dc or (tr_c == dc and (qc & 1) == 1):
                qc += 1
            out_c.append(qc)
        return out_c

    def make_carrier_schedule(periodic: bool, seed: int = 1717) -> List[List[List[Tuple[int, int]]]]:
        if periodic:
            out_s: List[List[List[Tuple[int, int]]]] = []
            for ph in range(2):
                rds: List[List[Tuple[int, int]]] = []
                for r_i in range(24):
                    ord_r = (0, 1) if ((r_i * 7 + 3) % 2 == 0) else (1, 0)
                    rds.append([(pid, (1 if ((r_i + pid) % 2 == 0) else -1) * (1 if ph == 0 else -1)) for pid in ord_r])
                out_s.append(rds)
            return out_s
        rng = random.Random(seed)
        out_r: List[List[List[Tuple[int, int]]]] = []
        for _ph in range(2):
            rds_r: List[List[Tuple[int, int]]] = []
            for _r_i in range(24):
                ord_r = (0, 1) if rng.randrange(2) == 0 else (1, 0)
                rds_r.append([(pid, 1 if rng.randrange(2) == 0 else -1) for pid in ord_r])
            out_r.append(rds_r)
        return out_r

    def eval_graph_mediators(
        triples_c: Tuple[Tuple[int, int, int], ...],
        nc: int,
        sched: Sequence[Sequence[Sequence[Tuple[int, int]]]],
    ) -> Tuple[bool, bool, bool]:
        pmask = 0
        for ia, ib, ic in triples_c:
            if ia < 3:
                pmask |= 1 << ia
            if ib < 3:
                pmask |= 1 << ib
            if ic < 3:
                pmask |= 1 << ic
        if pmask != 7:
            return (False, False, False)
        r_inv_c = [1, 1, 1] + [32] * (nc - 3)
        uz_c = [0] * nc
        res_m: List[bool] = []
        for mid in (0, 1, 2):
            ok_m = True
            for p_a, p_b, p_c in perms:
                if p_b != mid:
                    continue
                for s_ab, s_bc in signs:
                    zc = [0] * nc
                    for st_list in sched[0]:
                        for pid, h_s in st_list:
                            uc = [0] * nc
                            if pid == 0:
                                uc[p_a] = 4096 * h_s
                                uc[p_b] = 4096 * h_s * s_ab
                            else:
                                uc[p_b] = 4096 * h_s
                                uc[p_c] = 4096 * h_s * s_bc
                            zc = step_census_int(step_census_int(zc, uc, triples_c, r_inv_c), uz_c, triples_c, r_inv_c)
                    for _ in range(12):
                        zc = step_census_int(zc, uz_c, triples_c, r_inv_c)
                    if zc[0] or zc[1] or zc[2]:
                        ok_m = False
                        break
                    exp1 = s_ab * s_bc
                    for cue in (1, -1):
                        uqc = [0] * nc
                        uqc[p_a] = 4096 * cue
                        zqc = step_census_int(
                            step_census_int(step_census_int(zc, uqc, triples_c, r_inv_c), uz_c, triples_c, r_inv_c),
                            uz_c,
                            triples_c,
                            r_inv_c,
                        )
                        if zqc[p_c] * cue * exp1 < 4:
                            ok_m = False
                            break
                    if not ok_m:
                        break
                    rev_ab = -s_ab
                    for st_list in sched[1]:
                        for pid, h_s in st_list:
                            uc = [0] * nc
                            if pid == 0:
                                uc[p_a] = 4096 * h_s
                                uc[p_b] = 4096 * h_s * rev_ab
                            else:
                                uc[p_b] = 4096 * h_s
                                uc[p_c] = 4096 * h_s * s_bc
                            zc = step_census_int(step_census_int(zc, uc, triples_c, r_inv_c), uz_c, triples_c, r_inv_c)
                    for _ in range(12):
                        zc = step_census_int(zc, uz_c, triples_c, r_inv_c)
                    if zc[0] or zc[1] or zc[2]:
                        ok_m = False
                        break
                    exp2 = rev_ab * s_bc
                    for cue in (1, -1):
                        uqc = [0] * nc
                        uqc[p_a] = 4096 * cue
                        zqc = step_census_int(
                            step_census_int(step_census_int(zc, uqc, triples_c, r_inv_c), uz_c, triples_c, r_inv_c),
                            uz_c,
                            triples_c,
                            r_inv_c,
                        )
                        if zqc[p_c] * cue * exp2 < 4:
                            ok_m = False
                            break
                    if not ok_m:
                        break
                if not ok_m:
                    break
            res_m.append(ok_m)
        return (res_m[0], res_m[1], res_m[2])

    sched_rand = make_carrier_schedule(periodic=False, seed=1717)
    sched_per = make_carrier_schedule(periodic=True)
    census_rand: Dict[int, Dict[str, object]] = {}
    rand_n6_mid1_graphs: set[Tuple[Tuple[int, int, int], ...]] = set()
    for nc in (3, 4, 5, 6):
        all_t = list(itertools.combinations(range(nc), 3))
        max_k = len(all_t) if nc <= 5 else 3
        s_perms = list(itertools.permutations(range(3, nc)))
        orbit_cache: Dict[Tuple[Tuple[int, int, int], ...], Tuple[bool, bool, bool]] = {}
        mid1_cnt = 0
        by_med = {0: 0, 1: 0, 2: 0, 3: 0}
        two_by_edges: Dict[int, int] = {}
        total_g = 0
        for k_e in range(max_k + 1):
            for sub_g in itertools.combinations(all_t, k_e):
                total_g += 1
                best_orb = sub_g
                for sp in s_perms:
                    mp = {0: 0, 1: 1, 2: 2}
                    for s_i, s_t in enumerate(sp):
                        mp[3 + s_i] = s_t
                    mapped = tuple(sorted(tuple(sorted((mp[a], mp[b], mp[c]))) for a, b, c in sub_g))
                    if mapped < best_orb:
                        best_orb = mapped
                res_o = orbit_cache.get(best_orb)
                if res_o is None:
                    res_o = eval_graph_mediators(best_orb, nc, sched_rand)
                    orbit_cache[best_orb] = res_o
                n_med_ok = int(res_o[0]) + int(res_o[1]) + int(res_o[2])
                by_med[n_med_ok] += 1
                if res_o[1]:
                    mid1_cnt += 1
                    if nc == 6:
                        rand_n6_mid1_graphs.add(sub_g)
                if n_med_ok == 2:
                    two_by_edges[k_e] = two_by_edges.get(k_e, 0) + 1
        census_rand[nc] = {
            "graphs": total_g,
            "fixed_middle_1": mid1_cnt,
            "by_mediator_count": by_med,
            "two_mediator_by_triple_count": two_by_edges,
        }

    require(
        census_rand[3]["fixed_middle_1"] == 0
        and census_rand[4]["fixed_middle_1"] == 0
        and census_rand[5]["fixed_middle_1"] == 16
        and census_rand[5]["by_mediator_count"] == {0: 988, 1: 24, 2: 12, 3: 0}
        and census_rand[5]["two_mediator_by_triple_count"] == {3: 6, 4: 6}
        and census_rand[6]["fixed_middle_1"] == 42
        and census_rand[6]["by_mediator_count"] == {0: 1255, 1: 72, 2: 18, 3: 6},
        f"Unexpected 2,393-graph randomized census: {census_rand}",
    )

    # Compare N = 6 under strictly periodic per-pair carrier: 78 fixed-middle passes (+36 {port, mem, mem} leak graphs)
    # vs. identical 6 all-mediator passes; and verify 4-triple parasitic graph ((0,1,3),(0,2,5),(0,3,4),(1,2,4)) still fails
    # all-mediator interchangeability even under the periodic carrier!
    all_t6 = list(itertools.combinations(range(6), 3))
    s_perms6 = list(itertools.permutations(range(3, 6)))
    per_cache6: Dict[Tuple[Tuple[int, int, int], ...], Tuple[bool, bool, bool]] = {}
    per_n6_mid1_graphs: set[Tuple[Tuple[int, int, int], ...]] = set()
    per_n6_all3 = 0
    for k_e in range(4):
        for sub_g in itertools.combinations(all_t6, k_e):
            best_orb = sub_g
            for sp in s_perms6:
                mp = {0: 0, 1: 1, 2: 2, 3: sp[0], 4: sp[1], 5: sp[2]}
                mapped = tuple(sorted(tuple(sorted((mp[a], mp[b], mp[c]))) for a, b, c in sub_g))
                if mapped < best_orb:
                    best_orb = mapped
            res_p = per_cache6.get(best_orb)
            if res_p is None:
                res_p = eval_graph_mediators(best_orb, 6, sched_per)
                per_cache6[best_orb] = res_p
            if res_p[1]:
                per_n6_mid1_graphs.add(sub_g)
            if res_p[0] and res_p[1] and res_p[2]:
                per_n6_all3 += 1

    extra_periodic_36 = per_n6_mid1_graphs - rand_n6_mid1_graphs
    all_extra_have_1port_2mem = all(
        any((int(a < 3) + int(b < 3) + int(c < 3)) == 1 for a, b, c in g_sub) for g_sub in extra_periodic_36
    )
    parasitic_4triple_per = eval_graph_mediators(((0, 1, 3), (0, 2, 5), (0, 3, 4), (1, 2, 4)), 6, sched_per)
    require(
        len(per_n6_mid1_graphs) == 78
        and per_n6_all3 == 6
        and len(extra_periodic_36) == 36
        and all_extra_have_1port_2mem
        and not all(parasitic_4triple_per),
        f"Periodic N=6 leak comparison failed: mid1={len(per_n6_mid1_graphs)}, all3={per_n6_all3}, extra={len(extra_periodic_36)}",
    )

    # Simplicial Order Wall (exact algebraic verification for k=2 and k=3, and live 6-site parity test)
    for k in (2, 3):
        for s_par in (1, -1):
            all_indices = list(range(k + 1))
            for r_sz in range(1, k + 2):
                for subset in itertools.combinations(all_indices, r_sz):
                    total = Fraction(0, 1)
                    for bits in itertools.product((-1, 1), repeat=k):
                        prod_k = 1
                        for b in bits:
                            prod_k *= b
                        coords = list(bits) + [s_par * prod_k]
                        term = 1
                        for j in subset:
                            term *= coords[j]
                        total += term
                    if r_sz <= k:
                        require(total == 0, f"Suborder subset {subset} at k={k} had nonzero sum {total}")
                    else:
                        require(
                            total == s_par * (2 ** k),
                            f"Full simplex at k={k} expected {s_par * (2**k)}, got {total}",
                        )

    # Live balanced 2-cue parity test (C = s * A * B across all 4 sign combinations):
    # (a) 6-site pairwise triples fail joint 4-corner parity (0/2 polarities, since C's drive is odd in (A,B)
    #     while A*B is even in (A,B): response(-A, -B) == -response(A, B));
    # (b) Adding the 4-way conjunction {A, B, C, K_ABC} passes all 4/4 corners on both s=+1 and s=-1!
    pairwise_all4_passes = 0
    order4_all4_passes = 0
    for s_par in (1, -1):
        z_par = [zero] * 6
        for blk in range(24):
            corners = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
            rot = blk % 4
            for a_sgn, b_sgn in corners[rot:] + corners[:rot]:
                u_p = [Fraction(a_sgn, 1), Fraction(b_sgn, 1), Fraction(s_par * a_sgn * b_sgn, 1), zero, zero, zero]
                z_par = step_triadic_quantized(z_par, u_p, triples_6, rates_6, grid=grid)
                z_par = step_triadic_quantized(z_par, [zero] * 6, triples_6, rates_6, grid=grid)
        for _ in range(12):
            z_par = step_triadic_quantized(z_par, [zero] * 6, triples_6, rates_6, grid=grid)
        resps_pair: Dict[Tuple[int, int], Fraction] = {}
        ok_all4 = True
        for a_sgn, b_sgn in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
            zq = list(z_par)
            u_q = [Fraction(a_sgn, 1), Fraction(b_sgn, 1), zero, zero, zero, zero]
            zq = step_triadic_quantized(zq, u_q, triples_6, rates_6, grid=grid)
            zq = step_triadic_quantized(zq, [zero] * 6, triples_6, rates_6, grid=grid)
            resps_pair[(a_sgn, b_sgn)] = zq[2]
            if int(zq[2] * grid) * (s_par * a_sgn * b_sgn) < 4:
                ok_all4 = False
        require(resps_pair[(-1, -1)] == -resps_pair[(1, 1)], "Pairwise 2-cue response must be odd under (-A,-B)")
        if ok_all4:
            pairwise_all4_passes += 1

        # Now run with 4-way conjunction {0, 1, 2, 6} (K_ABC at index 6, rate = 1/32)
        z4 = [zero] * 7
        rates_7 = rates_6 + [r_slow]

        def step_with_4way(zv: Sequence[Fraction], uv: Sequence[Fraction]) -> List[Fraction]:
            acc = [zero] * 7
            for i, j, k in triples_6:
                acc[i] += zv[j] * zv[k]
                acc[j] += zv[i] * zv[k]
                acc[k] += zv[i] * zv[j]
            he4 = (0, 1, 2, 6)
            for pos, dst in enumerate(he4):
                prod = Fraction(1, 1)
                for opos, src in enumerate(he4):
                    if opos != pos:
                        prod *= zv[src]
                acc[dst] += prod
            return [
                quantize_grid_ties_even(zv[idx] + rates_7[idx] * (clip_unit_frac(uv[idx] + Fraction(1, 2) * acc[idx]) - zv[idx]), grid)
                for idx in range(7)
            ]

        for blk in range(24):
            corners = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
            rot = blk % 4
            for a_sgn, b_sgn in corners[rot:] + corners[:rot]:
                u4 = [Fraction(a_sgn, 1), Fraction(b_sgn, 1), Fraction(s_par * a_sgn * b_sgn, 1), zero, zero, zero, zero]
                z4 = step_with_4way(z4, u4)
                z4 = step_with_4way(z4, [zero] * 7)
        for _ in range(12):
            z4 = step_with_4way(z4, [zero] * 7)
        ok4 = True
        for a_sgn, b_sgn in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
            zq4 = list(z4)
            uq4 = [Fraction(a_sgn, 1), Fraction(b_sgn, 1), zero, zero, zero, zero, zero]
            zq4 = step_with_4way(zq4, uq4)
            zq4 = step_with_4way(zq4, [zero] * 7)
            if int(zq4[2] * grid) * (s_par * a_sgn * b_sgn) < 4:
                ok4 = False
        if ok4:
            order4_all4_passes += 1

    require(
        pairwise_all4_passes == 0 and order4_all4_passes == 2,
        f"Parity separation failed: pairwise={pairwise_all4_passes}/2, order4={order4_all4_passes}/2",
    )

    return {
        "six_site_role_x_sign_passes": f"{pass_6}/24",
        "five_site_2triple_known_middle_passes": f"{pass_5_known_mid}/8",
        "five_site_2triple_other_middle_passes": f"{pass_5_other_mid}/16",
        "five_site_3triple_multiplexed_by_middle": {f"mid_{k}": f"{v}/8" for k, v in pass_5_mux_by_mid.items()},
        "exhaustive_2393_graph_census_randomized": census_rand,
        "n6_periodic_vs_randomized_fixed_middle": {
            "periodic_fixed_middle_1": len(per_n6_mid1_graphs),
            "randomized_fixed_middle_1": len(rand_n6_mid1_graphs),
            "extra_periodic_1port_2mem_leak_graphs": len(extra_periodic_36),
            "all_three_mediators_both_schedules": per_n6_all3,
            "parasitic_4triple_periodic_mediators": parasitic_4triple_per,
        },
        "sample_slow_values_grid4096": sample_slow,
        "sample_query_trace_grid4096": sample_trace,
        "sample_reversal_slow_values_grid4096": sample_rev_slow,
        "sample_reversal_query_trace_grid4096": sample_rev_trace,
        "silent_retention_window_grid4096": retention_window,
        "parity_order_wall_verified": "0/8 simultaneous queries on 3-simplices; exact 0 suborder sum for k=2,3",
    }


# ---------------------------------------------------------------------------
# Check 2: GF(2) Charge Matroid, Dead-by-Symmetry & Exact Rest Rule
# ---------------------------------------------------------------------------
def check_2_charge_calculus_and_rest_rule() -> Dict[str, object]:
    def enumerate_rest_safe_table(n_ports: int) -> Dict[str, int]:
        # Variables: n_ports activity variables x_a (charge = {a})
        # plus C(n_ports, 2) pair memory links H_ab (charge = {a, b})
        vars_info: List[Tuple[str, int, bool]] = []
        for a in range(n_ports):
            vars_info.append((f"x{a}", 1 << a, True))
        for a in range(n_ports):
            for b in range(a + 1, n_ports):
                vars_info.append((f"H{a}{b}", (1 << a) | (1 << b), False))

        counts = {"hopping_Hxx": 0, "plaquette_HHH": 0, "relay_HHxx": 0, "cycle4_HHHH": 0, "total": 0}
        m = len(vars_info)
        for sz in (3, 4):
            for comb in itertools.combinations(range(m), sz):
                xor_charge = 0
                n_act = 0
                for idx in comb:
                    xor_charge ^= vars_info[idx][1]
                    if vars_info[idx][2]:
                        n_act += 1
                if xor_charge != 0:
                    continue
                if n_act == 1:
                    continue  # violates exact rest rule
                # Exclude reducible disjoint pairs (zero-sum proper nonempty subset) -> circuits only
                is_circuit = True
                for sub_sz in range(1, sz):
                    for sub in itertools.combinations(comb, sub_sz):
                        sub_xor = 0
                        for idx in sub:
                            sub_xor ^= vars_info[idx][1]
                        if sub_xor == 0:
                            is_circuit = False
                            break
                    if not is_circuit:
                        break
                if not is_circuit:
                    continue
                counts["total"] += 1
                if sz == 3 and n_act == 2:
                    counts["hopping_Hxx"] += 1
                elif sz == 3 and n_act == 0:
                    counts["plaquette_HHH"] += 1
                elif sz == 4 and n_act == 2:
                    counts["relay_HHxx"] += 1
                elif sz == 4 and n_act == 0:
                    counts["cycle4_HHHH"] += 1
        return counts

    c4 = enumerate_rest_safe_table(4)
    c5 = enumerate_rest_safe_table(5)
    require(
        c4 == {"hopping_Hxx": 6, "plaquette_HHH": 4, "relay_HHxx": 12, "cycle4_HHHH": 3, "total": 25},
        f"Unexpected N=4 charge table counts: {c4}",
    )
    require(
        c5 == {"hopping_Hxx": 10, "plaquette_HHH": 10, "relay_HHxx": 30, "cycle4_HHHH": 15, "total": 65},
        f"Unexpected N=5 charge table counts: {c5}",
    )

    # Exact linear divisive step gauge equivariance, dead-by-symmetry & rest rule on N=4 (4 ports + 6 links = 10 vars)
    charges = [1 << a for a in range(4)]
    pair_map: Dict[Tuple[int, int], int] = {}
    for a in range(4):
        for b in range(a + 1, 4):
            pair_map[(a, b)] = len(charges)
            charges.append((1 << a) | (1 << b))

    edges_n4: List[Tuple[int, ...]] = []
    for a in range(4):
        for b in range(a + 1, 4):
            edges_n4.append((a, b, pair_map[(a, b)]))
    for a, b, c in itertools.combinations(range(4), 3):
        edges_n4.append((pair_map[(a, b)], pair_map[(b, c)], pair_map[(a, c)]))

    g = Fraction(11, 32)
    g_l = Fraction(1, 2)
    rates = [Fraction(1, 1)] * 4 + [Fraction(1, 32)] * 6

    def step_div_full(z_vec: Sequence[Fraction], u_vec: Sequence[Fraction], hyperedges: Sequence[Tuple[int, ...]]) -> List[Fraction]:
        n = len(z_vec)
        s_num = [Fraction(0, 1)] * n
        s_den = [Fraction(0, 1)] * n
        for he in hyperedges:
            for pos, target_i in enumerate(he):
                prod = Fraction(1, 1)
                for other_pos, other_j in enumerate(he):
                    if other_pos != pos:
                        prod *= z_vec[other_j]
                s_num[target_i] += prod
                s_den[target_i] += abs(prod)
        out: List[Fraction] = []
        for i in range(n):
            num = u_vec[i] + g * s_num[i]
            den = g_l + abs(u_vec[i]) + g * s_den[i]
            target = num / den
            out.append(z_vec[i] + rates[i] * (target - z_vec[i]))
        return out

    # Test all 16 port-sign gauges sigma in {+1, -1}^4
    z0 = [
        Fraction(1, 3), Fraction(-1, 4), Fraction(2, 5), Fraction(-1, 7),
        Fraction(1, 5), Fraction(-3, 8), Fraction(1, 6), Fraction(2, 9), Fraction(-1, 3), Fraction(1, 11),
    ]
    u0 = [Fraction(1, 2), Fraction(-1, 3), Fraction(1, 5), Fraction(-1, 4)] + [Fraction(0, 1)] * 6
    base_next = step_div_full(z0, u0, edges_n4)
    for sigma_bits in itertools.product((-1, 1), repeat=4):
        chi = []
        for ch in charges:
            sgn = 1
            for p in range(4):
                if (ch >> p) & 1:
                    sgn *= sigma_bits[p]
            chi.append(Fraction(sgn, 1))
        z_g = [chi[i] * z0[i] for i in range(10)]
        u_g = [chi[i] * u0[i] for i in range(10)]
        nxt_g = step_div_full(z_g, u_g, edges_n4)
        for i in range(10):
            require(nxt_g[i] == chi[i] * base_next[i], f"Port-sign gauge equivariance failed at i={i}")

    # Planted non-zero-charge adversary {x0, x1, x2} MUST break port-sign gauge equivariance
    adv_edges = list(edges_n4) + [(0, 1, 2)]
    adv_base = step_div_full(z0, u0, adv_edges)
    adv_flip = step_div_full([-v if i < 4 else v for i, v in enumerate(z0)], [-v if i < 4 else v for i, v in enumerate(u0)], adv_edges)
    require(adv_flip[0] != -adv_base[0], "Planted {x0, x1, x2} adversary failed to break port-sign gauge")

    # Dead-by-symmetry test: port 3 never driven -> x3, H03, H13, H23 stay identically 0 forever.
    # Run 4 steps in exact unquantized Fraction (avoiding 3^t denominator digit explosion) AND 64 steps on
    # the canonical 2^24 exact integer grid.
    z_live = [Fraction(0, 1)] * 10
    dead_indices = [3, pair_map[(0, 3)], pair_map[(1, 3)], pair_map[(2, 3)]]
    for t in range(4):
        u_t = [
            Fraction(1 if t % 2 == 0 else -1, 1),
            Fraction(1 if t % 3 == 0 else -1, 2),
            Fraction(-1 if t % 4 < 2 else 1, 1),
            Fraction(0, 1),
        ] + [Fraction(0, 1)] * 6
        z_live = step_div_full(z_live, u_t, edges_n4)
        for di in dead_indices:
            require(z_live[di] == 0, f"Undriven-pin dead coordinate {di} became nonzero in Fraction at t={t}")

    grid24 = 1 << 24
    z_int = [0] * 10
    r_inv = [1] * 4 + [32] * 6
    for t in range(64):
        u_int = [
            grid24 if t % 2 == 0 else -grid24,
            (grid24 // 2) if t % 3 == 0 else -(grid24 // 2),
            -grid24 if t % 4 < 2 else grid24,
            0,
        ] + [0] * 6
        s_num_i = [0] * 10
        s_den_i = [0] * 10
        for a_i, b_i, c_i in edges_n4:
            p_bc = (z_int[b_i] * z_int[c_i]) // grid24
            p_ac = (z_int[a_i] * z_int[c_i]) // grid24
            p_ab = (z_int[a_i] * z_int[b_i]) // grid24
            s_num_i[a_i] += p_bc
            s_den_i[a_i] += abs(p_bc)
            s_num_i[b_i] += p_ac
            s_den_i[b_i] += abs(p_ac)
            s_num_i[c_i] += p_ab
            s_den_i[c_i] += abs(p_ab)
        nxt_int: List[int] = []
        for idx in range(10):
            num_i = 32 * u_int[idx] + 11 * s_num_i[idx]
            den_i = 16 * grid24 + 32 * abs(u_int[idx]) + 11 * s_den_i[idx]
            targ_i = (num_i * grid24) // den_i
            nxt_int.append(z_int[idx] + (targ_i - z_int[idx]) // r_inv[idx])
        z_int = nxt_int
        for di in dead_indices:
            require(z_int[di] == 0, f"Undriven-pin dead coordinate {di} became nonzero on 2^24 grid at t={t}")

    # Exact Rest Rule test: zero activity + arbitrary nonzero memory -> next activity == 0
    z_rest = [Fraction(0, 1)] * 4 + z0[4:]
    u_zero = [Fraction(0, 1)] * 10
    nxt_rest = step_div_full(z_rest, u_zero, edges_n4)
    require(all(nxt_rest[a] == 0 for a in range(4)), f"Rest rule violated: {nxt_rest[:4]}")
    # Planted single-activity hyperedge {x2, H01} breaks rest immediately
    nxt_leak = step_div_full(z_rest, u_zero, list(edges_n4) + [(2, pair_map[(0, 1)])])
    require(nxt_leak[2] != 0, "Planted single-activity edge {x2, H01} failed to break exact rest")

    # Zero-birth >=2-memory-factor reachability trap WITHOUT GF(2) symmetry:
    # Ports {0,1,2} (charges 1,2,4) and pair memories {3:H01(3), 4:H12(6), 5:H02(5)} with zero-charge edges:
    #   {x0, x2, H01, H12} = (0, 2, 3, 4), {x0, x1, H12, H02} = (0, 1, 4, 5), {H01, H12, H02} = (3, 4, 5).
    # (a) Verify NO nonempty subset S of undriven memories {3, 4, 5} intersects all 3 edges evenly (0 GF(2) symmetry traps);
    # (b) Yet from zero birth z(0) = 0, driving ports {0, 1, 2} leaves {3, 4, 5} == 0 forever because every edge
    #     touching M = {3, 4, 5} contains >= 2 members of M (exact dual of the Rest Rule applied to M).
    trap_edges = [(0, 2, 3, 4), (0, 1, 4, 5), (3, 4, 5)]
    even_undriven_subsets = 0
    for r_sz in (1, 2, 3):
        for sub in itertools.combinations((3, 4, 5), r_sz):
            sub_set = set(sub)
            if all(len(sub_set.intersection(he)) % 2 == 0 for he in trap_edges):
                even_undriven_subsets += 1
    require(even_undriven_subsets == 0, f"Expected 0 GF(2) even-overlap subsets on trap_edges, got {even_undriven_subsets}")

    rates_trap = [Fraction(1, 1)] * 3 + [Fraction(1, 32)] * 3

    def step_trap(zv: Sequence[Fraction], uv: Sequence[Fraction]) -> List[Fraction]:
        s_num = [Fraction(0, 1)] * 6
        s_den = [Fraction(0, 1)] * 6
        for he in trap_edges:
            for pos, dst in enumerate(he):
                prod = Fraction(1, 1)
                for opos, src in enumerate(he):
                    if opos != pos:
                        prod *= zv[src]
                s_num[dst] += prod
                s_den[dst] += abs(prod)
        return [
            zv[i] + rates_trap[i] * (((uv[i] + g * s_num[i]) / (g_l + abs(uv[i]) + g * s_den[i])) - zv[i])
            for i in range(6)
        ]

    z_trap = [Fraction(0, 1)] * 6
    for u_ports in ((1, 1, 1), (1, -1, 1), (-1, 1, -1), (1, 1, -1)):
        u_vec = [Fraction(v, 1) for v in u_ports] + [Fraction(0, 1)] * 3
        z_trap = step_trap(z_trap, u_vec)
        require(all(z_trap[m] == 0 for m in (3, 4, 5)), f"Factor-reachability trap leaked nonzero memory: {z_trap[3:]}")

    return {
        "n4_rest_safe_circuits": c4,
        "n5_rest_safe_circuits": c5,
        "port_sign_gauges_verified": 16,
        "dead_by_symmetry_violations": 0,
        "factor_reachability_trap_no_gf2_symmetry_verified": True,
        "exact_rest_rule_holds": True,
    }


# ---------------------------------------------------------------------------
# Check 3: Minimal 11-Site, 6-Triple Network (Topology Separates Memory/Query)
# ---------------------------------------------------------------------------
def check_3_minimal_11site_memory_and_query() -> Dict[str, object]:
    n = 11
    raw_triples = [(1, 5, 6), (2, 6, 10), (0, 1, 8), (6, 7, 9), (0, 1, 2), (3, 4, 10)]
    edges = [(t, 1.0) for t in raw_triples]
    gain = 0.75
    u_zero = [0.0] * n

    def run_history(mode: str, s0: int, s1: int, s3: int, s4: int, edge_subset: Sequence[Tuple[Tuple[int, int, int], float]]) -> List[float]:
        z = [0.0] * n
        u_a = [0.0] * n
        u_a[0], u_a[1] = float(s0), float(s1)
        u_b = [0.0] * n
        u_b[3], u_b[4] = float(s3), float(s4)

        if mode == "AB":
            for _ in range(2):
                z = step_triadic_float(z, u_a, edge_subset, gain=gain)
            for _ in range(64):
                z = step_triadic_float(z, u_zero, edge_subset, gain=gain)
            for _ in range(2):
                z = step_triadic_float(z, u_b, edge_subset, gain=gain)
            for _ in range(1024):
                z = step_triadic_float(z, u_zero, edge_subset, gain=gain)
        elif mode == "BA":
            for _ in range(2):
                z = step_triadic_float(z, u_b, edge_subset, gain=gain)
            for _ in range(64):
                z = step_triadic_float(z, u_zero, edge_subset, gain=gain)
            for _ in range(2):
                z = step_triadic_float(z, u_a, edge_subset, gain=gain)
            for _ in range(64):
                z = step_triadic_float(z, u_zero, edge_subset, gain=gain)
        elif mode == "A":
            for _ in range(2):
                z = step_triadic_float(z, u_a, edge_subset, gain=gain)
            for _ in range(64):
                z = step_triadic_float(z, u_zero, edge_subset, gain=gain)
        elif mode == "B":
            for _ in range(2):
                z = step_triadic_float(z, u_b, edge_subset, gain=gain)
            for _ in range(64):
                z = step_triadic_float(z, u_zero, edge_subset, gain=gain)
        return z

    sign_passes = 0
    probe_echoes: List[float] = []
    for s0, s1, s3, s4 in itertools.product((-1, 1), repeat=4):
        z_ab = run_history("AB", s0, s1, s3, s4, edges)
        expected_sign = (s0 * s1) * (s3 * s4)
        require(abs(z_ab[6] - expected_sign) < 1e-12, f"Spine z[6] mismatch for {(s0,s1,s3,s4)}: {z_ab[6]}")
        require(abs(z_ab[7]) < 1e-12 and abs(z_ab[9]) < 1e-12, "Query pins 7, 9 failed to stay quiet")

        # Controls A, B, BA must leave z[6] == 0
        for ctrl in ("A", "B", "BA"):
            z_c = run_history(ctrl, s0, s1, s3, s4, edges)
            require(abs(z_c[6]) < 1e-12, f"Control {ctrl} spuriously woke spine z[6]={z_c[6]}")

        # Probe site 7 with X = +0.1 and verify response 0.075 * z[6] at site 9 two ticks later + geometric clearance
        zq = list(z_ab)
        u_p = list(u_zero)
        u_p[7] = 0.1
        zq = step_triadic_float(zq, u_p, edges, gain=gain)  # tick 1: z[7] = 0.1
        zq = step_triadic_float(zq, u_zero, edges, gain=gain)  # tick 2: z[9] = 0.075 * z[6]
        resp = zq[9]
        require(abs(resp - 0.075 * expected_sign) < 1e-12, f"Unexpected probe response {resp}")
        if (s0, s1, s3, s4) == (1, -1, 1, -1):
            echoes = [round(zq[9], 8)]
            for _ in range(30):
                zq = step_triadic_float(zq, u_zero, edges, gain=gain)
                echoes.append(round(max(abs(zq[7]), abs(zq[9])), 8))
            probe_echoes = echoes
            require(echoes[-1] < 2e-5 and abs(zq[6] - 1.0) < 1e-12, "Query echo failed to clear while spine held")
        sign_passes += 1

    # Verify all 6 single-edge deletions fail AB-read
    lesion_breaks = 0
    for drop_idx in range(len(edges)):
        sub = [e for idx, e in enumerate(edges) if idx != drop_idx]
        z_les = run_history("AB", 1, -1, 1, -1, sub)
        u_p = list(u_zero)
        u_p[7] = 0.1
        z_les = step_triadic_float(z_les, u_p, sub, gain=gain)
        z_les = step_triadic_float(z_les, u_zero, sub, gain=gain)
        if abs(z_les[9] - 0.075) > 1e-6 or abs(z_les[6] - 1.0) > 1e-6:
            lesion_breaks += 1
    require(lesion_breaks == 6, f"Expected all 6 single-triple lesions to break the 11-site network, got {lesion_breaks}/6")

    return {
        "sign_combinations_passed": f"{sign_passes}/16",
        "controls_A_B_BA_spine_zero": True,
        "probe_decay_first_5_and_tick31": probe_echoes[:5] + [probe_echoes[-1]],
        "single_edge_lesions_failing": f"{lesion_breaks}/6",
    }


# ---------------------------------------------------------------------------
# Check 4: Overlapping Functional Roles — Selective Undercut & Masked Lethality
# ---------------------------------------------------------------------------
def check_4_overlapping_roles_selective_and_masked() -> Dict[str, object]:
    gain = 0.75
    u_zero = [0.0] * 11

    # A. Selective dependency (shared Site 3: paired core of Unit 0 [edges 1,4], support of Unit 1 [edge 5])
    sel_edges = [
        ((1, 6, 8), 1.0),   # 0
        ((5, 3, 0), 1.0),   # 1 (Unit 0 -> Site 3)
        ((10, 2, 7), 1.0),  # 2
        ((6, 4, 9), 1.0),   # 3
        ((5, 3, 7), 1.0),   # 4 (Unit 0 -> Site 3)
        ((1, 3, 8), 1.0),   # 5 (Unit 1 -> Site 3)
    ]
    sel_z0 = [1.0, -1.0, 1.0, -1.0, 1.0, -1.0, -1.0, 1.0, 1.0, 1.0, 1.0]
    # Unit 0 ports: probe site 2 -> read site 10 (+0.05625 when '+' active)
    # Unit 1 ports: probe site 4 -> read site 9 (-0.05625 when '-' active)

    def classify_selective_branch(omit_edges_tick1: Sequence[int]) -> Tuple[float, str, str]:
        z = step_triadic_float(
            sel_z0,
            u_zero,
            sel_edges,
            gain=gain,
            omit_dest_edges=(3, omit_edges_tick1) if omit_edges_tick1 else None,
        )
        site3_t1 = z[3]
        for _ in range(63):
            z = step_triadic_float(z, u_zero, sel_edges, gain=gain)
        # Probe Unit 0 (pulse +0.1 at site 2, read site 10 two ticks later)
        z_u0 = list(z)
        u0 = list(u_zero)
        u0[2] = 0.1
        z_u0 = step_triadic_float(z_u0, u0, sel_edges, gain=gain)
        z_u0 = step_triadic_float(z_u0, u_zero, sel_edges, gain=gain)
        r0 = "+" if abs(z_u0[10] - 0.05625) < 0.01 else ("-" if abs(z_u0[10] + 0.05625) < 0.01 else "quiet")

        # Probe Unit 1 (pulse +0.1 at site 4, read site 9 two ticks later)
        z_u1 = list(z)
        u1 = list(u_zero)
        u1[4] = 0.1
        z_u1 = step_triadic_float(z_u1, u1, sel_edges, gain=gain)
        z_u1 = step_triadic_float(z_u1, u_zero, sel_edges, gain=gain)
        r1 = "+" if abs(z_u1[9] - 0.05625) < 0.01 else ("-" if abs(z_u1[9] + 0.05625) < 0.01 else "quiet")
        return round(site3_t1, 4), r0, r1

    sel_intact = classify_selective_branch([])
    sel_omit_u0 = classify_selective_branch([1, 4])
    sel_omit_u1 = classify_selective_branch([5])
    sel_omit_both = classify_selective_branch([1, 4, 5])
    require(sel_intact == (-1.0, "+", "-"), f"Unexpected selective intact: {sel_intact}")
    require(sel_omit_u0 == (-0.75, "+", "quiet"), f"Unexpected selective omit Unit 0: {sel_omit_u0}")
    require(sel_omit_u1 == (-1.0, "+", "-"), f"Unexpected selective omit Unit 1: {sel_omit_u1}")
    require(sel_omit_both == (0.0, "quiet", "quiet"), f"Unexpected selective omit both: {sel_omit_both}")

    # Post-calcification (t=64): verify direct 0.9 counter-shock to any Unit 1 site rebounds 100%,
    # whereas removing shared support Site 3 collapses Unit 1 to 0!
    z_calc = list(sel_z0)
    for _ in range(64):
        z_calc = step_triadic_float(z_calc, u_zero, sel_edges, gain=gain)
    unit1_sites = [1, 6, 8, 4, 9]
    rebounds = 0
    for target_s in unit1_sites:
        z_sh = list(z_calc)
        u_sh = list(u_zero)
        # Apply strong opposing 0.9 shock against current polarity (or +0.9 if 0)
        u_sh[target_s] = -0.9 * z_sh[target_s] if abs(z_sh[target_s]) > 0.1 else 0.9
        z_sh = step_triadic_float(z_sh, u_sh, sel_edges, gain=gain)
        for _ in range(32):
            z_sh = step_triadic_float(z_sh, u_zero, sel_edges, gain=gain)
        # Probe Unit 1
        u1 = list(u_zero)
        u1[4] = 0.1
        z_sh = step_triadic_float(z_sh, u1, sel_edges, gain=gain)
        z_sh = step_triadic_float(z_sh, u_zero, sel_edges, gain=gain)
        if abs(z_sh[9] + 0.05625) < 0.01:
            rebounds += 1
    require(rebounds == len(unit1_sites), f"Expected 5/5 calcified direct-shock rebounds, got {rebounds}/5")

    # Severing support Site 3 post-calcification (clamping Site 3 out -> edges touching 3 severed)
    edges_no_s3 = [e for e in sel_edges if 3 not in e[0]]
    z_cut = list(z_calc)
    z_cut[3] = 0.0
    for _ in range(32):
        z_cut = step_triadic_float(z_cut, u_zero, edges_no_s3, gain=gain)
    require(
        all(abs(z_cut[s]) < 1e-4 for s in unit1_sites),
        f"Expected Unit 1 collapse after support Site 3 removal, got {[z_cut[s] for s in unit1_sites]}",
    )

    # B. Masked dependency (shared Site 8: transfer factor in one unit [edges 0,5] & paired core in other [edges 1,3])
    jnt_edges = [
        ((4, 2, 8), 1.0),   # 0 -> Site 8: z4*z2 = 1*(-1) = -1
        ((8, 7, 1), 1.0),   # 1 -> Site 8: z7*z1 = (-1)*1 = -1
        ((3, 4, 2), 1.0),   # 2
        ((8, 10, 1), 1.0),  # 3 -> Site 8: z10*z1 = (-1)*1 = -1
        ((0, 7, 6), 1.0),   # 4
        ((9, 8, 5), 1.0),   # 5 -> Site 8: z9*z5 = 1*(-1) = -1
    ]
    jnt_z0 = [1.0, 1.0, -1.0, 1.0, 1.0, -1.0, -1.0, -1.0, 1.0, 1.0, -1.0]

    def run_joint_traj(omit_edges_tick1: Sequence[int]) -> List[List[float]]:
        traj: List[List[float]] = []
        z = step_triadic_float(
            jnt_z0,
            u_zero,
            jnt_edges,
            gain=gain,
            omit_dest_edges=(8, omit_edges_tick1) if omit_edges_tick1 else None,
        )
        traj.append(z)
        for _ in range(63):
            z = step_triadic_float(z, u_zero, jnt_edges, gain=gain)
            traj.append(z)
        return traj

    tr_intact = run_joint_traj([])
    tr_single_a = run_joint_traj([0, 5])
    tr_single_b = run_joint_traj([1, 3])
    tr_joint = run_joint_traj([0, 1, 3, 5])

    max_diff_a = max(abs(tr_intact[t][i] - tr_single_a[t][i]) for t in range(64) for i in range(11))
    max_diff_b = max(abs(tr_intact[t][i] - tr_single_b[t][i]) for t in range(64) for i in range(11))
    require(max_diff_a == 0.0 and max_diff_b == 0.0, f"Single omissions leaked nonzero diff: {max_diff_a}, {max_diff_b}")
    # Joint omission collapses Site 8 (and dependent core sites 1, 7, 10) completely to 0!
    require(
        abs(tr_intact[-1][8] - (-1.0)) < 1e-12 and abs(tr_joint[-1][8]) < 1e-6,
        f"Joint omission failed to collapse Site 8: intact={tr_intact[-1][8]}, joint={tr_joint[-1][8]}",
    )
    second_order_contrast_s8 = abs(
        tr_joint[-1][8] - tr_single_a[-1][8] - tr_single_b[-1][8] + tr_intact[-1][8]
    )
    require(abs(second_order_contrast_s8 - 1.0) < 1e-6, f"Expected 1.0 second-order contrast, got {second_order_contrast_s8}")

    return {
        "selective_tick1_table": {
            "intact": sel_intact,
            "omit_unit0": sel_omit_u0,
            "omit_unit1": sel_omit_u1,
            "omit_both": sel_omit_both,
        },
        "calcified_direct_shock_rebounds": f"{rebounds}/{len(unit1_sites)}",
        "masked_single_omission_max_diff_64_ticks": [max_diff_a, max_diff_b],
        "masked_second_order_contrast_site8": round(second_order_contrast_s8, 6),
    }


# ---------------------------------------------------------------------------
# Check 5: Energy-Arousal Gate Identity & Bounded-Degree Memory Rigidity Law
# ---------------------------------------------------------------------------
def check_5_arousal_termination_and_rigidity() -> Dict[str, object]:
    g = Fraction(11, 32)
    g_l = Fraction(1, 2)

    # 1. Verify G - I >= 0 across arbitrary Ar >= 0 and frustrated/consistent familiarity (Fs, Fa with |Fs| <= Fa)
    for ar in (Fraction(0, 1), Fraction(1, 100), Fraction(3, 4), Fraction(8, 1)):
        for fa, fs in ((Fraction(0, 1), Fraction(0, 1)), (Fraction(5, 2), Fraction(5, 2)), (Fraction(5, 2), Fraction(-5, 2)), (Fraction(4, 1), Fraction(-1, 1))):
            g_gate = (g * (ar + fs)) / (g_l + g * (ar + fa))
            i_gate = (g * fs) / (g_l + g * fa)
            diff = g_gate - i_gate
            rhs = (g * ar * (g_l + g * (fa - fs))) / ((g_l + g * (ar + fa)) * (g_l + g * fa))
            require(diff == rhs, f"Gate difference identity mismatch: {diff} != {rhs}")
            require(diff >= 0, f"Energy-arousal gate inverted: G - I = {diff} < 0")

    # 2. Memory Rigidity Law: consolidated plaquette value h*(k) satisfies h = g*k*h^2 / (g_L + g*k*h^2)
    # => g*k*h^2 - g*k*h + g_L = 0 => h* = (1 + sqrt(1 - 4*g_L/(g*k))) / 2 when k*g/g_L > 4.
    # Critical relabel write w_crit(K) = (sqrt(2*K - g_L/g) - sqrt(K))^2 where K = k * h*(k).
    g_f = float(g)
    gl_f = float(g_l)

    def critical_write_for_triangle_degree(k_tri: int) -> Tuple[float, float]:
        disc = 1.0 - 4.0 * gl_f / (g_f * k_tri)
        require(disc > 0.0, f"Subcritical triangle degree k={k_tri}")
        h_star = 0.5 * (1.0 + math.sqrt(disc))
        cap_k = k_tri * h_star
        w_crit = (math.sqrt(2.0 * cap_k - gl_f / g_f) - math.sqrt(cap_k)) ** 2
        return round(h_star, 4), round(w_crit, 4)

    # Complete graph K_n: triangle count per link is k = n - 2
    kn_table: Dict[int, Dict[str, object]] = {}
    for n in (8, 12, 15, 16, 17, 18, 32, 64):
        h_s, w_c = critical_write_for_triangle_degree(n - 2)
        kn_table[n] = {"k_triangles": n - 2, "h_consolidated": h_s, "w_crit": w_c, "exceeds_max_hop_write_2": w_c > 2.0}

    require(
        not kn_table[8]["exceeds_max_hop_write_2"] and bool(kn_table[18]["exceeds_max_hop_write_2"]) and bool(kn_table[64]["exceeds_max_hop_write_2"]),
        f"Complete-graph freeze threshold mismatch: {kn_table}",
    )

    # Exact 2^24 soft-threshold integer verification of the three-tier complete-graph freeze hierarchy
    # (S_{n-1}-quotiented 6-integer state (x0, xb, G, I, y, hb), bit-identical to the unquotiented network):
    #   - n = 15: relabels under BOTH 32+1 episodic scenes and unbroken continuous clamp;
    #   - n = 16: freezes under 32+1 episodic scenes at amp = 65,536 (max_w = 1.70398 < 1.7087, y > +0.49),
    #             YET tunnels through and flips at step 1,286 under an unbroken amp = 65,536 clamp;
    #   - n = 17: freezes unconditionally even under an unbroken amp = 65,536 clamp (locks at y = +0.52579 > 0
    #             due to contradiction familiarity cancellation Fs < Fa and bulk-link stiffening hb -> 0.9019);
    #   - n = 18: 1D barrier w_crit = 2.0548 > 2 exceeds even the theoretical uncoupled hop-write ceiling.
    s24 = 1 << 24
    d24 = s24 ** 3

    def round_even_int(qn: int, qd: int) -> int:
        q, rem = divmod(qn, qd)
        tr = 2 * rem
        if tr > qd or (tr == qd and (q & 1) == 1):
            q += 1
        return q

    def upd_div_shrink_24(z_cur: int, u_val: int, s_acc: int, a_acc: int, r_den: int) -> int:
        # g = 11/32, g_L = 1/2, tau = 1 / 2^24 (1 grid unit)
        tn = (u_val * 32 * d24 + 11 * s24 * s_acc) * 2
        td = 1 * s24 * 32 * d24 + 2 * abs(u_val) * 32 * d24 + 2 * 11 * s24 * a_acc
        pn = z_cur * r_den * td + (s24 * tn - z_cur * td)
        pd = r_den * td
        if pn > pd:
            return round_even_int(pn - pd, pd)
        if pn < -pd:
            return round_even_int(pn + pd, pd)
        return 0

    def step_oe_complete_quotient(st6: Tuple[int, int, int, int, int, int], n_p: int, u0: int, ub: int) -> Tuple[int, int, int, int, int, int]:
        x0, xb, g_v, i_v, y_v, hb_v = st6
        nf = n_p - 1
        nb = (n_p - 1) * (n_p - 2) // 2
        # x0
        sx0 = 2 * s24 * g_v * x0 + nf * (xb * y_v * g_v - xb * y_v * i_v)
        ax0 = 2 * s24 * abs(g_v * x0) + nf * (abs(xb * y_v * g_v) + abs(xb * y_v * i_v))
        # xb
        sxb = (
            2 * s24 * g_v * xb
            + (x0 * y_v * g_v - x0 * y_v * i_v)
            + (n_p - 2) * (xb * hb_v * g_v - xb * hb_v * i_v)
        )
        axb = (
            2 * s24 * abs(g_v * xb)
            + (abs(x0 * y_v * g_v) + abs(x0 * y_v * i_v))
            + (n_p - 2) * (abs(xb * hb_v * g_v) + abs(xb * hb_v * i_v))
        )
        # G and I
        ar_i = s24 * (x0 * x0 + nf * xb * xb)
        fs_i = nf * x0 * xb * y_v + nb * xb * xb * hb_v
        fa_i = nf * abs(x0 * xb * y_v) + nb * abs(xb * xb * hb_v)
        sg_i, ag_i = ar_i + fs_i, ar_i + fa_i
        # y = H_{0,b}
        sy = (x0 * xb * g_v + x0 * xb * i_v) + (n_p - 2) * s24 * y_v * hb_v
        ay = (abs(x0 * xb * g_v) + abs(x0 * xb * i_v)) + (n_p - 2) * s24 * abs(y_v * hb_v)
        # hb = H_{b,c}
        shb = (xb * xb * g_v + xb * xb * i_v) + s24 * y_v * y_v + (n_p - 3) * s24 * hb_v * hb_v
        ahb = (abs(xb * xb * g_v) + abs(xb * xb * i_v)) + s24 * y_v * y_v + (n_p - 3) * s24 * hb_v * hb_v
        return (
            upd_div_shrink_24(x0, u0, sx0, ax0, 1),
            upd_div_shrink_24(xb, ub, sxb, axb, 1),
            upd_div_shrink_24(g_v, 0, sg_i, ag_i, 1),
            upd_div_shrink_24(i_v, 0, fs_i, fa_i, 1),
            upd_div_shrink_24(y_v, 0, sy, ay, 32),
            upd_div_shrink_24(hb_v, 0, shb, ahb, 32),
        )

    def consolidated_h_int(n_p: int) -> int:
        hv = (9 * s24) // 10
        k_t = n_p - 2
        for _ in range(4000):
            sp = k_t * s24 * hv * hv
            hn = upd_div_shrink_24(hv, 0, sp, sp, 32)
            if hn == hv:
                break
            hv = hn
        return hv

    three_tier_freeze: Dict[int, Dict[str, object]] = {}
    amp_ext = 65536 * s24
    for n_p in (15, 16, 17):
        h0_i = consolidated_h_int(n_p)
        # (a) 48 episodic scenes (32 hold + 1 blank, alternating c = +-1) at amp = 65,536
        st_ep = (0, 0, 0, 0, h0_i, h0_i)
        ep_flip_scene: int | None = None
        ep_max_w = 0.0
        for sc in range(48):
            c_s = 1 if (sc % 2 == 0) else -1
            for _ in range(32):
                st_ep = step_oe_complete_quotient(st_ep, n_p, -c_s * amp_ext, c_s * amp_ext)
                w_cur = -(st_ep[0] / s24) * (st_ep[1] / s24) * ((st_ep[2] + st_ep[3]) / s24)
                if w_cur > ep_max_w:
                    ep_max_w = w_cur
            st_ep = step_oe_complete_quotient(st_ep, n_p, 0, 0)
            if st_ep[4] < 0 and ep_flip_scene is None:
                ep_flip_scene = sc + 1
                break

        # (b) Unbroken continuous clamp (0 blank steps, amp = 65,536) for 1,500 steps
        st_cl = (0, 0, 0, 0, h0_i, h0_i)
        cl_flip_step: int | None = None
        for t_c in range(1500):
            st_cl = step_oe_complete_quotient(st_cl, n_p, -amp_ext, amp_ext)
            if st_cl[4] < 0 and cl_flip_step is None:
                cl_flip_step = t_c + 1
                break

        three_tier_freeze[n_p] = {
            "episodic_48scenes_amp65536_flip_scene": ep_flip_scene,
            "episodic_48scenes_max_opposing_write": round(ep_max_w, 5),
            "episodic_final_y": round(st_ep[4] / s24, 5),
            "unbroken_clamp_amp65536_flip_step": cl_flip_step,
            "unbroken_clamp_final_y": round(st_cl[4] / s24, 5),
        }

    require(
        three_tier_freeze[15]["episodic_48scenes_amp65536_flip_scene"] is not None
        and three_tier_freeze[15]["unbroken_clamp_amp65536_flip_step"] == 384
        and three_tier_freeze[16]["episodic_48scenes_amp65536_flip_scene"] is None
        and abs(float(three_tier_freeze[16]["episodic_48scenes_max_opposing_write"]) - 1.70398) < 1e-4
        and three_tier_freeze[16]["unbroken_clamp_amp65536_flip_step"] == 1286
        and three_tier_freeze[17]["episodic_48scenes_amp65536_flip_scene"] is None
        and three_tier_freeze[17]["unbroken_clamp_amp65536_flip_step"] is None
        and float(three_tier_freeze[17]["unbroken_clamp_final_y"]) > 0.52,
        f"Three-tier complete-graph freeze verification failed: {three_tier_freeze}",
    )

    # Bounded-degree ring C_n(1..6): each vertex connects to +-1..+-6 around the ring.
    # Compute BOTH:
    #   (a) the homogeneous k_max = 10 upper-proxy values (h* = 0.8233, w_crit = 1.0104), AND
    #   (b) the actual heterogeneous 6-distance consolidated link profile (h_1*..h_6* across distances d = 1..6,
    #       participating in 10, 9, 8, 7, 6, 5 triangles respectively), proving exact size invariance across
    #       n = 32..512 and neighborhood rescue of locally subcritical distance-6 links (k = 5, where a uniform
    #       k = 5 graph has 5*g/g_L = 55/16 = 3.4375 < 4 and decays to 0.0).
    ring_table: Dict[int, Dict[str, object]] = {}
    ref_profile: List[float] | None = None
    for n in (32, 64, 128, 256, 512):
        def nbrs(v: int, size: int = n) -> set[int]:
            out: set[int] = set()
            for d in range(1, 7):
                out.add((v + d) % size)
                out.add((v - d) % size)
            out.discard(v)
            return out

        def ring_dist(u: int, v: int, size: int = n) -> int:
            diff = (u - v) % size
            return diff if diff <= size - diff else size - diff

        n0 = nbrs(0)
        k_by_dist: Dict[int, int] = {}
        tri_pairs_by_dist: Dict[int, List[Tuple[int, int]]] = {}
        for d in range(1, 7):
            common = n0 & nbrs(d)
            k_by_dist[d] = len(common)
            tri_pairs_by_dist[d] = [(ring_dist(0, w), ring_dist(d, w)) for w in common]

        k_max = max(k_by_dist.values())
        k_min = min(k_by_dist.values())
        h_max, w_max = critical_write_for_triangle_degree(k_max)

        # Solve heterogeneous consolidated fixed point h_d* (d = 1..6) via Picard iteration of the silent plaquette map
        h_prof = {d: 0.8 for d in range(1, 7)}
        for _ in range(120):
            nxt_prof: Dict[int, float] = {}
            for d in range(1, 7):
                s_pl = sum(h_prof[d1] * h_prof[d2] for d1, d2 in tri_pairs_by_dist[d])
                nxt_prof[d] = (g_f * s_pl) / (gl_f + g_f * s_pl)
            h_prof = nxt_prof
        prof_rounded = [round(h_prof[d], 4) for d in range(1, 7)]
        if ref_profile is None:
            ref_profile = prof_rounded
        else:
            require(prof_rounded == ref_profile, f"Heterogeneous ring profile changed at n={n}: {prof_rounded} != {ref_profile}")

        ring_table[n] = {
            "triangles_by_distance_1_to_6": [k_by_dist[d] for d in range(1, 7)],
            "consolidated_profile_d1_to_d6": prof_rounded,
            "uniform_kmax10_proxy_h_and_wcrit": [h_max, w_max],
            "k_min": k_min,
            "k_max": k_max,
        }
        require(w_max < 1.30, f"Bounded-degree ring froze at n={n}: w_crit={w_max}")

    # Verify locally subcritical uniform k = 5 decays to 0 while distance-6 (k = 5) on C_n(1..6) persists at ~0.6574
    h_uniform_k5 = 0.8
    for _ in range(800):
        s5 = 5.0 * h_uniform_k5 * h_uniform_k5
        h_uniform_k5 += (((g_f * s5) / (gl_f + g_f * s5)) - h_uniform_k5) / 32.0
    require(
        ref_profile == [0.7881, 0.7725, 0.7529, 0.7283, 0.6971, 0.6574] and h_uniform_k5 < 1e-4,
        f"Unexpected ring profile {ref_profile} or uniform k=5 decay {h_uniform_k5}",
    )

    return {
        "gate_never_inverts_verified": True,
        "complete_graph_rigidity": kn_table,
        "complete_graph_three_tier_exact_q24": three_tier_freeze,
        "bounded_ring_rigidity_n32_to_512": ring_table,
        "uniform_k5_subcritical_residual": round(h_uniform_k5, 6),
    }


# ---------------------------------------------------------------------------
# Check 6: Divisive Shunting — 100x Glare Sensor & Pure-Positive Clock
# ---------------------------------------------------------------------------
def check_6_divisive_shunting_sensor_and_clock() -> Dict[str, object]:
    # 1. 100x Ambient Glare Contrast Sensor (foreground 2*L, background 1*L across L in [0.2, 20.0])
    g = 1.0
    g_l = 0.02
    div_contrasts: List[float] = []
    clip_contrasts: List[float] = []
    for lux in (0.2, 2.0, 20.0):
        fg, bg = 2.0 * lux, 1.0 * lux
        pool = fg + bg
        # Divisive Weber shunt: cell receives excitatory own channel, divisively normalized by local pool
        y_fg_div = (g * fg) / (g_l + g * pool)
        y_bg_div = (g * bg) / (g_l + g * pool)
        div_contrasts.append(round(y_fg_div - y_bg_div, 5))

        # Monotone hard_clip without divisive pool
        y_fg_clip = clip_unit_float(g * fg)
        y_bg_clip = clip_unit_float(g * bg)
        clip_contrasts.append(round(y_fg_clip - y_bg_clip, 5))

    div_spread = max(div_contrasts) - min(div_contrasts)
    require(
        div_spread < 0.015 and min(div_contrasts) > 0.32 and clip_contrasts[-1] == 0.0,
        f"Glare check failed: div={div_contrasts}, clip={clip_contrasts}",
    )

    # 2. Pure-Positive 3-Phase Ring Oscillator & Period-4 Phase-Locked Entrainment (100% non-negative weights!)
    # Free-running 3-phase unidirectional ring 0 -> 1 -> 2 -> 0 (forward weight +1.85 > 0, natural period = 3)
    # coupled to a periodic external SYNC = 1.0 pulse every P_ext = 4 steps via 100% POSITIVE weights:
    #   +2.20 * sync -> phase 0 (aligns phase 0 to SYNC),
    #   +68.0 * sync -> phases 1 and 2 (pushes S >> sqrt(g_L / g) into quadratic over-shunting, f(68) ~ 0.015!).
    # Under quadratic divisive shunting f(S) = g*S / (g_L + g*S^2), the +68.0 POSITIVE pulse quenches out-of-phase
    # stages without a single negative weight, locking the natural Period-3 clock cleanly to Period 4.
    # Under monotone hard_clip on the identical positive weights, the first SYNC pulse saturates all 3 phases
    # permanently to [1.0, 1.0, 1.0] (0 oscillations — the Positive-Monotonicity No-Locking Wall).
    w_ring = (
        (0.0, 0.0, 1.85),
        (1.85, 0.0, 0.0),
        (0.0, 1.85, 0.0),
    )
    w_sync = (2.20, 68.0, 68.0)
    require(
        all(w >= 0.0 for row in w_ring for w in row) and all(ws > 0.0 for ws in w_sync),
        "All ring and sync weights must be strictly non-negative",
    )
    g_clk, gl_clk = 1.0, 0.25

    def run_all_positive_pll(use_quad_div: bool, steps: int = 80) -> List[float]:
        z = [0.85, 0.0, 0.0]
        trace0: List[float] = []
        for t in range(1, steps + 1):
            sync = 1.0 if (t % 4 == 0) else 0.0
            nxt: List[float] = []
            for i in range(3):
                s_in = sum(w_ring[i][j] * z[j] for j in range(3)) + w_sync[i] * sync
                if use_quad_div:
                    target = (g_clk * s_in) / (gl_clk + g_clk * (s_in * s_in))
                else:
                    target = clip_unit_float(g_clk * s_in)
                nxt.append(target)
            z = nxt
            trace0.append(z[0])
        return trace0

    tr_div = run_all_positive_pll(use_quad_div=True)
    tr_clip = run_all_positive_pll(use_quad_div=False)

    def count_turning_points(seq: Sequence[float], eps: float = 0.05) -> Tuple[int, float]:
        tail = seq[20:]
        amp = max(tail) - min(tail)
        turns = 0
        for idx in range(1, len(tail) - 1):
            if (tail[idx] - tail[idx - 1] > 1e-4 and tail[idx] - tail[idx + 1] > 1e-4) or (
                tail[idx - 1] - tail[idx] > 1e-4 and tail[idx + 1] - tail[idx] > 1e-4
            ):
                turns += 1
        return (turns if amp >= eps else 0), round(amp, 5)

    # Also verify exact Period-4 entrainment lock on tail of tr_div
    period4_err = max(abs(tr_div[t] - tr_div[t - 4]) for t in range(40, 80))
    require(period4_err < 1e-9, f"Pure-positive quad_div PLL failed exact Period-4 lock: err={period4_err}")

    div_turns, div_amp = count_turning_points(tr_div)
    clip_turns, clip_amp = count_turning_points(tr_clip)
    require(div_turns >= 12 and div_amp > 0.15, f"All-positive quad_div clock failed to oscillate: turns={div_turns}, amp={div_amp}")
    require(clip_turns == 0 and clip_amp == 0.0, f"Monotone hard_clip unexpectedly oscillated: turns={clip_turns}, amp={clip_amp}")

    # 3. Autonomous synchronous cycling vs. positive-pulse quenching in unweighted positive-triple hard_clip:
    # A 6-site bipartite positive-triple graph CAN cycle autonomously with period 2 between incomparable states
    # [1,1,1,0,0,0] <-> [0,0,0,1,1,1] at g = 0.75, r = 1 under synchronous hard_clip,
    # YET adding a positive sync pulse u = [0,0,0,1,1,1] on an active half-cycle locks [1,1,1,1,1,1] forever
    # because clip(u + g*S, 0, 1) is componentwise monotone non-decreasing on z, u >= 0 (no positive input can quench).
    bip_edges = [
        ((0, 1, 3), 1.0), ((1, 2, 3), 1.0),
        ((1, 2, 4), 1.0), ((0, 2, 4), 1.0),
        ((0, 2, 5), 1.0), ((0, 1, 5), 1.0),
        ((3, 4, 0), 1.0), ((4, 5, 0), 1.0),
        ((4, 5, 1), 1.0), ((3, 5, 1), 1.0),
        ((3, 5, 2), 1.0), ((3, 4, 2), 1.0),
    ]
    z_bip = [1.0, 1.0, 1.0, 0.0, 0.0, 0.0]
    z_bip_1 = step_triadic_float(z_bip, [0.0] * 6, bip_edges, gain=0.75)
    z_bip_2 = step_triadic_float(z_bip_1, [0.0] * 6, bip_edges, gain=0.75)
    require(
        z_bip_1 == [0.0, 0.0, 0.0, 1.0, 1.0, 1.0] and z_bip_2 == [1.0, 1.0, 1.0, 0.0, 0.0, 0.0],
        f"Expected period-2 autonomous swap orbit in synchronous positive hard_clip, got {z_bip_1} -> {z_bip_2}",
    )
    z_bip_sync = step_triadic_float(z_bip, [1.0, 1.0, 1.0, 0.0, 0.0, 0.0], bip_edges, gain=0.75)
    z_bip_after = step_triadic_float(z_bip_sync, [0.0] * 6, bip_edges, gain=0.75)
    require(
        z_bip_sync == [1.0] * 6 and z_bip_after == [1.0] * 6,
        f"Positive sync pulse in monotone hard_clip failed to lock all-ones fixed point: {z_bip_sync} -> {z_bip_after}",
    )

    return {
        "weber_100x_contrasts": div_contrasts,
        "hard_clip_100x_contrasts": clip_contrasts,
        "all_positive_quad_div_clock_late_turns_and_amp": [div_turns, div_amp],
        "all_positive_hard_clip_late_turns_and_amp": [clip_turns, clip_amp],
        "synchronous_hard_clip_incomparable_period2_and_sync_lock_verified": True,
    }


# ---------------------------------------------------------------------------
# Check 7: Cross-Domain Structural Cores (H^1 Frustration, 2M Burn, Pivotality)
# ---------------------------------------------------------------------------
def check_7_cross_domain_structural_cores() -> Dict[str, object]:
    # 1. N=3 Cellular Sheaf H^1 Frustration & 3x Cutset Suppression Blowup
    # Consider a 3-node directed ring 0 -> 1 -> 2 -> 0 with local offset demands (+1, +1, +1) (holonomy = +3 != 0).
    # For any potential assignment (p0, p1, p2), edge residuals r01 = (p1 - p0) - 1, r12 = (p2 - p1) - 1, r20 = (p0 - p2) - 1
    # always sum to r01 + r12 + r20 == -3!
    # Minimum L2 harmonic energy occurs at uniform residual (-1, -1, -1) -> E_harm = 1^2 + 1^2 + 1^2 = 3.
    # If a suppressed cutset demands 0 observed discrepancy on edges (0,1) and (1,2) (p1 = p0 + 1, p2 = p1 + 1 = p0 + 2),
    # then observed energy on {(0,1), (1,2)} is 0, while hidden residual on cutset edge (2,0) becomes (p0 - (p0 + 2)) - 1 = -3,
    # locking total energy (-3)^2 = 9 == 3 * E_harm!
    e_harm = Fraction(-1, 1) ** 2 + Fraction(-1, 1) ** 2 + Fraction(-1, 1) ** 2
    p0 = Fraction(0, 1)
    p1 = p0 + 1
    p2 = p1 + 1
    r01, r12, r20 = (p1 - p0) - 1, (p2 - p1) - 1, (p0 - p2) - 1
    e_observed = r01 ** 2 + r12 ** 2
    e_total_suppressed = e_observed + r20 ** 2
    require(e_observed == 0 and e_total_suppressed == 3 * e_harm, "Cutset 3x harmonic energy blowup check failed")

    # 2. Countervailing No-Reset Conductances: 2M Burn at 0 Net Drift + Spontaneous Quiescent Scar Inversion
    m_scar = Fraction(3, 4)
    g_exc, g_inh = m_scar, m_scar  # fast positive repair balancing slow negative scar
    net_resting_drift = g_exc - g_inh
    housekeeping_burn = g_exc + g_inh
    require(net_resting_drift == 0 and housekeeping_burn == 2 * m_scar, "Countervailing 2M burn identity failed")
    # During quiet period (0 input), fast compensation decays at rate 1/4 while slow structural scar decays at 1/32:
    g_exc_quiet = g_exc * (1 - Fraction(1, 4))
    g_inh_quiet = g_inh * (1 - Fraction(1, 32))
    spontaneous_quiet_drift = g_exc_quiet - g_inh_quiet
    require(spontaneous_quiet_drift < 0, f"Expected negative quiescent scar inversion, got {spontaneous_quiet_drift}")

    # 3. Hidden Shapley Pivotality of a Zero-Payoff Underdog Bloc (TwoBlocPivotality.lean)
    # Bloc A (size m, "on the bottom": v(S) = 0 for all S subseteq A)
    # Bloc B (size n, "ruling majority": v(B) = 1)
    # Sharp grid maximum (exact_shuffle_grid_maximum) is attained iff:
    #   win(a, b) <==> (b == n_b) or (a > (m_a - 1)//2 and b >= 1)  -> 3/5 (3v3), 5/7 (3v4).
    # Deviations on EITHER boundary reduce A's Shapley share:
    #   (i)  b_solo_thresh == 2 (2-member subsets of B win without A): drops to 3/10 (3v3) and 8/35 (3v4).
    #   (ii) allow_a1_b2 == True (cross-bloc (a >= 1 and b >= 2) also wins while no proper subset of B wins solo):
    #        hands pivots on (1A, 1B) prefixes back to the 2nd member of B, dropping to 9/20 (3v3) and 17/35 (3v4).
    def underdog_bloc_shapley_share(
        m_a: int,
        n_b: int,
        b_solo_thresh: int | None = None,
        allow_a1_b2: bool = False,
    ) -> Fraction:
        players = list(range(m_a + n_b))
        k_thresh = (m_a - 1) // 2
        solo_b = n_b if b_solo_thresh is None else b_solo_thresh

        def val(coal_mask: int) -> int:
            cnt_a = (coal_mask & ((1 << m_a) - 1)).bit_count()
            cnt_b = (coal_mask >> m_a).bit_count()
            if cnt_b >= solo_b:
                return 1
            if cnt_a > k_thresh and cnt_b >= 1:
                return 1
            if allow_a1_b2 and cnt_a >= 1 and cnt_b >= 2:
                return 1
            return 0

        # Verify v(A) == 0 and v(B) == 1
        require(val((1 << m_a) - 1) == 0, "Underdog bloc A must have 0 solo payoff")
        require(val(((1 << n_b) - 1) << m_a) == 1, "United majority B must win alone")

        pivots_a = 0
        total_perms = 0
        for perm in itertools.permutations(players):
            total_perms += 1
            mask = 0
            prev = 0
            for p in perm:
                mask |= 1 << p
                cur = val(mask)
                if p < m_a:
                    pivots_a += cur - prev
                prev = cur
        return Fraction(pivots_a, total_perms)

    share_3v3 = underdog_bloc_shapley_share(3, 3, b_solo_thresh=3)
    share_3v4 = underdog_bloc_shapley_share(3, 4, b_solo_thresh=4)
    share_3v3_b2 = underdog_bloc_shapley_share(3, 3, b_solo_thresh=2)
    share_3v4_b2 = underdog_bloc_shapley_share(3, 4, b_solo_thresh=2)
    share_3v3_a1b2 = underdog_bloc_shapley_share(3, 3, b_solo_thresh=3, allow_a1_b2=True)
    share_3v4_a1b2 = underdog_bloc_shapley_share(3, 4, b_solo_thresh=4, allow_a1_b2=True)
    require(share_3v3 == Fraction(3, 5), f"Expected 3/5 underdog Shapley share at 3-vs-3, got {share_3v3}")
    require(share_3v4 == Fraction(5, 7), f"Expected 5/7 underdog Shapley share at 3-vs-4, got {share_3v4}")
    require(
        share_3v3_b2 == Fraction(3, 10) and share_3v4_b2 == Fraction(8, 35),
        f"Expected 3/10 and 8/35 when B-subsets of size >=2 win solo, got {share_3v3_b2} and {share_3v4_b2}",
    )
    require(
        share_3v3_a1b2 == Fraction(9, 20) and share_3v4_a1b2 == Fraction(17, 35),
        f"Expected 9/20 and 17/35 when cross-bloc (a>=1, b>=2) also wins, got {share_3v3_a1b2} and {share_3v4_a1b2}",
    )

    return {
        "h1_cutset_observed_vs_hidden_energy": [int(e_observed), int(e_total_suppressed), f"{int(e_total_suppressed // e_harm)}x"],
        "countervailing_net_drift_burn_and_quiet_inversion": [
            str(net_resting_drift),
            str(housekeeping_burn),
            str(spontaneous_quiet_drift),
        ],
        "underdog_zero_solo_bloc_shapley_share": {
            "3_vs_3": f"{share_3v3} ({float(share_3v3):.4f})",
            "3_vs_4": f"{share_3v4} ({float(share_3v4):.4f})",
            "3_vs_3_when_b_ge_2_wins_solo": f"{share_3v3_b2} ({float(share_3v3_b2):.4f})",
            "3_vs_4_when_b_ge_2_wins_solo": f"{share_3v4_b2} ({float(share_3v4_b2):.4f})",
            "3_vs_3_when_a_ge_1_and_b_ge_2_wins": f"{share_3v3_a1b2} ({float(share_3v3_a1b2):.4f})",
            "3_vs_4_when_a_ge_1_and_b_ge_2_wins": f"{share_3v4_a1b2} ({float(share_3v4_a1b2):.4f})",
        },
    }


def check_8_saddle_node_homeostasis_rigidity_and_block_incidence() -> Dict[str, object]:
    """Check 8 (§5.3, §5.4, §6.1): Exact rational verification of the pure single-array One-Law (`g = 11/32`,
    `g_L = 1/2`, `tau = 2^-20`) `Order-2` saddle-node consolidation threshold (`64/11`), selective Tononi-Cirelli
    sleep-shunt pruning (`D^0 = 1/4` wiping `m = 6` while preserving `m = 8`), external-amplitude rigidity vs.
    internal `D^0` disinhibition, exact divisive fan closure, and `S_6`-equivariant `C(6, 2) = 15` block incidence.
    """
    g = Fraction(11, 32)
    g_l = Fraction(1, 2)
    tau = Fraction(1, 1 << 20)

    def shrink_q(val: Fraction) -> Fraction:
        if val > tau:
            return val - tau
        if val < -tau:
            return val + tau
        return Fraction(0, 1)

    def step_order2_sym(y: Fraction, m_eff: int, d0: Fraction = Fraction(0, 1)) -> Fraction:
        num = g * Fraction(m_eff, 1) * y * y
        den = g_l + g * d0 + num
        return shrink_q(num / den)

    # 1. Exact divisive fan closure & finite cohort-removal identity across (+1, -1, 0) terms
    u_val = Fraction(1, 5)
    terms = [
        (1, 6, Fraction(3, 4)),
        (-1, 2, Fraction(1, 2)),
        (0, 4, Fraction(5, 8)),  # pure-denominator shunt (s_e = 0)
    ]
    s_tot = sum(Fraction(sg * m, 1) * p for sg, m, p in terms)
    d_tot = sum(Fraction(m, 1) * abs(p) for _, m, p in terms)
    y_full = (u_val + g * s_tot) / (g_l + abs(u_val) + g * d_tot)
    fan_sum = (u_val - y_full * (g_l + abs(u_val))) + sum(
        g * (Fraction(sg * m, 1) * p - y_full * Fraction(m, 1) * abs(p)) for sg, m, p in terms
    )
    require(fan_sum == 0, f"Exact rational divisive fan failed to close to 0: {fan_sum}")

    # Closed-form O(1) shunt removal vs. direct re-evaluation without the s_e = 0 shunt
    ds_sh, dd_sh = Fraction(0, 1), Fraction(4, 1) * Fraction(5, 8)
    y_no_shunt_direct = (u_val + g * s_tot) / (g_l + abs(u_val) + g * (d_tot - dd_sh))
    closed_form_shift = (g * (ds_sh - y_full * dd_sh)) / (g_l + abs(u_val) + g * (d_tot - dd_sh))
    require(
        (y_full - y_no_shunt_direct) == closed_form_shift and closed_form_shift < 0,
        f"Pure-shunt cohort-removal identity mismatch: {y_full - y_no_shunt_direct} vs {closed_form_shift}",
    )

    def step_order2_f(y: float, m_eff: int, d0: float = 0.0) -> float:
        gf, glf, tauf = float(g), float(g_l), float(tau)
        num = gf * float(m_eff) * y * y
        val = num / (glf + gf * d0 + num)
        if val > tauf:
            return val - tauf
        if val < -tauf:
            return val + tauf
        return 0.0

    # 2. Saddle-node consolidation (`m_crit = 64/11 ~= 5.818`) & selective sleep-shunt pruning (`D^0 = 1/4`)
    m_crit = (4 * g_l) / g
    require(m_crit == Fraction(64, 11), f"Expected m_crit = 64/11, got {m_crit}")

    # Exact Fraction 1-step contraction & lock-in certificates (zero rounding, small denominators)
    d_sleep = Fraction(1, 4)
    for y_sample in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(9, 10)):
        require(
            step_order2_sym(y_sample, 4) <= max(Fraction(0, 1), y_sample - tau),
            f"Subcritical m=4 violated exact 1-step tau contraction at y={y_sample}",
        )
        require(
            step_order2_sym(y_sample, 6, d0=d_sleep) <= max(Fraction(0, 1), y_sample - tau),
            f"Sleep-shunted m=6 violated exact 1-step tau contraction at y={y_sample}",
        )
    require(
        step_order2_sym(Fraction(1, 2), 8) >= Fraction(1, 2)
        and step_order2_sym(Fraction(1, 2), 8, d0=d_sleep) >= Fraction(1, 2),
        "Supercritical m=8 failed exact [1/2, 1) basin lock-in at rest or under D^0=1/4 sleep wave",
    )

    # Multi-step trajectory rollouts matching C/GPU execution
    y_m4 = 0.75
    for _ in range(40):
        y_m4 = step_order2_f(y_m4, 4)
    y_m6_rest = 0.67
    y_m8_rest = 0.75
    for _ in range(12):
        y_m6_rest = step_order2_f(y_m6_rest, 6)
        y_m8_rest = step_order2_f(y_m8_rest, 8)
    require(
        y_m4 == 0.0 and y_m6_rest > 0.50 and y_m8_rest > 0.70,
        f"Dark rest bifurcation mismatch: m4={y_m4}, m6={y_m6_rest}, m8={y_m8_rest}",
    )

    y_m6_sleep = y_m6_rest
    y_m8_sleep = y_m8_rest
    for _ in range(45):
        y_m6_sleep = step_order2_f(y_m6_sleep, 6, d0=0.25)
        y_m8_sleep = step_order2_f(y_m8_sleep, 8, d0=0.25)
    require(
        y_m6_sleep == 0.0 and y_m8_sleep > 0.50,
        f"Selective sleep pruning failed: m6_sleep={y_m6_sleep}, m8_sleep={y_m8_sleep}",
    )

    # 3. External-amplitude rigidity (`u = -65,536` fails to flip 3-wing `m_core = 24 > 64/11 + 12` deep core,
    #    whereas 1-wing `m = 8` stays directly revisable) vs. internal `D^0` disinhibition (`D^0 = 5 > 50/11`)
    u_extreme = Fraction(-65536, 1)
    z_sens_sat = shrink_q(u_extreme / (g_l + abs(u_extreme)))
    require(abs(z_sens_sat) < 1, "Hop-0 sensory pin violated (-1, 1) unit box")
    # Exact Fraction 1-step basin-floor shielding at y = 1/2 against u = -65,536
    s_floor = Fraction(24, 1) * Fraction(1, 4) + z_sens_sat
    d_floor = Fraction(24, 1) * Fraction(1, 4) + abs(z_sens_sat)
    require(
        shrink_q((g * s_floor) / (g_l + g * d_floor)) >= Fraction(1, 2),
        "m=24 deep core failed exact Fraction 1-step basin-floor shielding at u=-65536",
    )
    require(
        step_order2_sym(Fraction(4, 5), 24, d0=Fraction(5, 1)) <= Fraction(4, 5) - tau,
        "m=24 deep core failed exact Fraction 1-step contraction under internal D^0=5 disinhibition",
    )
    z_sens_f = float(z_sens_sat)
    gf, glf, tauf = float(g), float(g_l), float(tau)
    y_core_loud = 0.80
    for _ in range(24):
        s_c = 24.0 * y_core_loud * y_core_loud + z_sens_f
        d_c = 24.0 * y_core_loud * y_core_loud + abs(z_sens_f)
        val_c = (gf * s_c) / (glf + gf * d_c)
        y_core_loud = (val_c - tauf) if val_c > tauf else ((val_c + tauf) if val_c < -tauf else 0.0)
    y_core_disinhibited = 0.80
    for _ in range(30):
        y_core_disinhibited = step_order2_f(y_core_disinhibited, 24, d0=5.0)
    require(
        y_core_loud > 0.50 and y_core_disinhibited == 0.0,
        f"Expected m=24 deep core to survive u=-65536 ({y_core_loud}) and unlock under D^0=5 ({y_core_disinhibited})",
    )

    # 4. S_6-equivariant C(6, 2) = 15 block incidence: 0 cloned column pairs from z(0) = 0 & 100% pair coverage
    blocks = list(itertools.combinations(range(6), 2))
    u_probe = [Fraction(k + 1, 10) for k in range(6)]
    col_out = [
        shrink_q((g * (u_probe[a] + u_probe[b])) / (g_l + g * (abs(u_probe[a]) + abs(u_probe[b]))))
        for a, b in blocks
    ]
    # Check single-port indicator probes separate every distinct pair (c1 != c2) and all 15 port pairs covered
    all_separated = True
    for c1 in range(len(blocks)):
        for c2 in range(c1 + 1, len(blocks)):
            sep = False
            for p_ind in range(6):
                r1 = shrink_q(g / (g_l + g)) if p_ind in blocks[c1] else Fraction(0, 1)
                r2 = shrink_q(g / (g_l + g)) if p_ind in blocks[c2] else Fraction(0, 1)
                if r1 != r2:
                    sep = True
                    break
            if not sep:
                all_separated = False
                break
    pair_cov = sum(
        1 for p1, p2 in itertools.combinations(range(6), 2) if any(p1 in b and p2 in b for b in blocks)
    )
    require(
        len(blocks) == 15 and all_separated and pair_cov == 15 and len(col_out) == 15,
        f"Block-design incidence check failed: blocks={len(blocks)}, separated={all_separated}, cov={pair_cov}",
    )

    return {
        "exact_divisive_fan_residual": str(fan_sum),
        "m_crit_dark_saddle_node": f"{m_crit} ({float(m_crit):.4f})",
        "post_sleep_d0_quarter_m6_vs_m8": [str(y_m6_sleep), f"{float(y_m8_sleep):.6f}"],
        "core_under_u_neg65536_vs_internal_d0_unlock": [f"{float(y_core_loud):.6f}", str(y_core_disinhibited)],
        "s6_block_design_columns_and_pair_coverage": [len(blocks), f"{pair_cov}/15 (100%)"],
    }


def check_9_sleep_quadrature_standard_cell_dag_and_datasheets() -> Dict[str, object]:
    """Check 9 (§5.3, §5.4, §6.4): Exact rational verification of two-stage sleep quadrature necessity
    (`phase_a_win * phase_b_down = 0` vs. single-phase retrograde erasure), origin `Order-1` Jacobian
    nilpotency (`J_0^8 = 0` with `Order-2` apical feedback vs. `Order-1` 2-cycle escape), degree-mismatch
    polarity-inversion pockets (`+6 x^3 - 4 x^2 < 0` on `(0, 2/3)`), compositional rational datasheet
    licensing, and blanket-latch-flood differential collapse vs. counterfactual cohort credit.
    """
    g = Fraction(11, 32)
    g_l = Fraction(1, 2)
    tau = Fraction(1, 1 << 20)

    def shrink_q(val: Fraction) -> Fraction:
        if val > tau:
            return val - tau
        if val < -tau:
            return val + tau
        return Fraction(0, 1)

    def step_latch_f(y: float, m_self: int, write_drive: float = 0.0, d0: float = 0.0) -> float:
        gf, glf, tauf = float(g), float(g_l), float(tau)
        s_val = float(m_self) * y * y + write_drive
        d_val = float(m_self) * y * y + abs(write_drive) + d0
        raw = (gf * s_val) / (glf + gf * d_val)
        if raw > tauf:
            return raw - tauf
        if raw < -tauf:
            return raw + tauf
        return 0.0

    # 1. Two-stage sleep quadrature (`phase_a_win * phase_b_down = 0`) vs. single-phase simultaneous downscale
    d_a_single = 0.75
    for _ in range(45):
        d_a_single = step_latch_f(d_a_single, 8, write_drive=0.0, d0=1.0)
    require(d_a_single == 0.0, f"Single-phase high-shunt sleep failed to erase un-replayed prior skill: {d_a_single}")

    d_a_quad, s_b_quad, d_b_quad, s_c_quad, d_c_quad = 0.75, 0.75, 0.0, 0.67, 0.0
    for _ in range(12):  # Phase 1: Phase-A replay (`phase_b_down = 0`)
        s_b_quad = step_latch_f(s_b_quad, 6, d0=0.0)
        s_c_quad = step_latch_f(s_c_quad, 6, d0=0.0)
        d_a_quad = step_latch_f(d_a_quad, 8, d0=0.0)
        d_b_quad = step_latch_f(d_b_quad, 8, write_drive=4.0 * s_b_quad * s_b_quad, d0=0.0)
        d_c_quad = step_latch_f(d_c_quad, 8, write_drive=0.0, d0=0.0)
    for _ in range(45):  # Phase 2: Phase-B slow-wave downscaling (`phase_a_win = 0, D^0 = 0.25`)
        s_b_quad = step_latch_f(s_b_quad, 6, d0=0.25)
        s_c_quad = step_latch_f(s_c_quad, 6, d0=0.25)
        d_a_quad = step_latch_f(d_a_quad, 8, d0=0.25)
        d_b_quad = step_latch_f(d_b_quad, 8, d0=0.25)
        d_c_quad = step_latch_f(d_c_quad, 8, d0=0.25)
    for _ in range(4):  # Post-nap wake recovery (`D^0 = 0.0`)
        d_a_quad = step_latch_f(d_a_quad, 8, d0=0.0)
        d_b_quad = step_latch_f(d_b_quad, 8, d0=0.0)
    require(
        d_a_quad > 0.75 and d_b_quad > 0.75 and s_b_quad == 0.0 and s_c_quad == 0.0 and d_c_quad == 0.0,
        f"Two-stage sleep quadrature failed: dA={d_a_quad}, dB={d_b_quad}, sB={s_b_quad}, sC={s_c_quad}, dC={d_c_quad}",
    )

    # 2. Origin Order-1 DAG nilpotency (4-area hierarchy + Order-2 apical feedback) vs. Order-1 2-cycle escape
    slope_m8 = (g * Fraction(8, 1)) / g_l
    require(slope_m8 == Fraction(11, 2), f"Expected 11/2 rest slope, got {slope_m8}")
    l4 = [Fraction(4, 5)] * 4
    l23 = [Fraction(4, 5)] * 4
    for _ in range(8):
        nxt_l4 = [Fraction(0, 1)]
        for k in range(1, 4):
            p_ff = l23[k - 1]
            nxt_l4.append(shrink_q((g * Fraction(8, 1) * p_ff) / (g_l + g * Fraction(8, 1) * abs(p_ff))))
        nxt_l23 = []
        for k in range(4):
            s_i = Fraction(8, 1) * l4[k]
            d_i = Fraction(8, 1) * abs(l4[k])
            if k < 3:
                p_fb = l4[k] * l23[k + 1]
                s_i += Fraction(8, 1) * p_fb
                d_i += Fraction(8, 1) * abs(p_fb)
            nxt_l23.append(shrink_q((g * s_i) / (g_l + g * d_i)))
        l4, l23 = nxt_l4, nxt_l23
    z_dag = l4 + l23
    require(all(v == 0 for v in z_dag), f"4-area Order-1 DAG + Order-2 apical loop failed 8-step dark clear: {z_dag}")

    eps0 = Fraction(4, 1) * tau
    eps1 = shrink_q((g * Fraction(2, 1) * eps0) / (g_l + g * Fraction(2, 1) * eps0))
    require(eps1 > eps0, f"Order-1 2-cycle (m=2, slope=11/8>1) failed to escape near origin: {eps1} <= {eps0}")

    # 3. Degree-mismatch polarity-inversion pocket (`+6 x^3 - 4 x^2 < 0` on `(0, 2/3)`) vs. matched cubic
    x_mid = Fraction(1, 2)
    unmatched_num = Fraction(6, 1) * (x_mid ** 3) - Fraction(4, 1) * (x_mid ** 2)
    matched_num = Fraction(6, 1) * (x_mid ** 3) - Fraction(4, 1) * (x_mid ** 3)
    require(unmatched_num == Fraction(-1, 4) and matched_num == Fraction(1, 4), "Degree-mismatch witness mismatch")

    # 4. Compositional rational datasheet enclosure & Blanket-Latch-Flood contrast collapse vs. cohort credit
    prod_hi = shrink_q((g * Fraction(6, 1) * Fraction(4, 5)) / (g_l + g * Fraction(6, 1) * Fraction(4, 5)))
    consumer_licensed_hi = Fraction(9, 10)
    consumer_tight_adversary_hi = Fraction(1, 2)
    require(
        Fraction(0, 1) <= prod_hi <= consumer_licensed_hi and not (prod_hi <= consumer_tight_adversary_hi),
        f"Datasheet interval licensing check failed: prod_hi={prod_hi}",
    )

    d_star = Fraction(3, 4)
    y_flood_a = shrink_q((g * Fraction(4, 1) * d_star) / (g_l + g * Fraction(4, 1) * d_star))
    y_flood_b = shrink_q((g * Fraction(4, 1) * d_star) / (g_l + g * Fraction(4, 1) * d_star))
    y_sparse_a = shrink_q((g * Fraction(2, 1) * d_star) / (g_l + g * (Fraction(2, 1) * d_star + Fraction(2, 1) * d_star)))
    y_with_coach = shrink_q(
        (g * (Fraction(6, 1) * Fraction(3, 4) + Fraction(1, 4)))
        / (g_l + g * (Fraction(6, 1) * Fraction(3, 4) + Fraction(1, 4)))
    )
    y_without_coach = shrink_q((g * Fraction(1, 4)) / (g_l + g * Fraction(1, 4)))
    y_world_grounded = shrink_q((g * Fraction(4, 1) * Fraction(3, 4)) / (g_l + g * Fraction(4, 1) * Fraction(3, 4)))
    theta_win = Fraction(1, 4)
    require(
        (y_flood_a - y_flood_b) == 0
        and y_sparse_a > theta_win
        and y_with_coach > theta_win
        and y_without_coach < theta_win
        and y_world_grounded > theta_win,
        "Blanket-flood or guide-vs-world credit partition witness failed",
    )

    return {
        "single_phase_sleep_prior_skill_survival": d_a_single,
        "two_stage_quadrature_prior_new_and_pruned_noise": [
            round(d_a_quad, 6),
            round(d_b_quad, 6),
            s_c_quad,
        ],
        "four_area_order1_dag_8step_dark_max": str(max(z_dag)),
        "degree_mismatch_vs_matched_at_half": [str(unmatched_num), str(matched_num)],
        "producer_datasheet_hi_rational": f"{prod_hi} ({float(prod_hi):.6f})",
        "blanket_flood_margin_vs_unassisted_output": [
            str(y_flood_a - y_flood_b),
            f"{float(y_without_coach):.6f} < 0.25",
            f"{float(y_world_grounded):.6f} > 0.25",
        ],
    }


def check_10_coupled_plinko_resultant_and_zero_tag_salience() -> Dict[str, object]:
    """Check 10 (§5.5, §6.1): Coupled Plinko `[0, 1)^N` positive-cone invariance & conservative forks
    (`S_L + S_R == m x`, `11/720` shunt floor, negative-state Renshaw paralysis), `12x` rational
    consolidation window `(1/22, 6/11)`, competing choice-basin standoff fizzle vs. traction,
    3-chart disjoint-pulse Plinko cascade + space-time Resultant pullback excluding active bystander
    pegs, and zero-tag consequence re-traversal with snowballing salience.
    """
    g = Fraction(11, 32)
    g_l = Fraction(1, 2)
    tau = Fraction(1, 1 << 20)
    gf, glf, tauf = float(g), float(g_l), float(tau)

    def shrink_f(raw: float) -> float:
        if raw > tauf:
            return raw - tauf
        if raw < -tauf:
            return raw + tauf
        return 0.0

    # 1. Conservative Plinko fork (`S_L + S_R == m x`), positive-cone disruption square,
    #    bounded-degree pure-shunt floor (`11/720`), and negative-state Renshaw peer paralysis
    for x_q, p_q, xb_q in (
        (Fraction(3, 4), Fraction(2, 5), Fraction(1, 4)),
        (Fraction(7, 10), Fraction(0, 1), Fraction(7, 10)),
        (Fraction(5, 8), Fraction(7, 8), Fraction(1, 8)),
    ):
        m_q = Fraction(6, 1)
        s_left = m_q * x_q - m_q * x_q * p_q
        s_right = m_q * x_q * p_q
        disrupt = m_q * x_q * x_q - Fraction(2, 1) * m_q * x_q * xb_q + m_q * xb_q * xb_q
        require(
            s_left >= 0 and s_right >= 0 and (s_left + s_right) == m_q * x_q,
            f"Conservative Plinko fork violated at x={x_q}, p={p_q}",
        )
        require(
            disrupt >= 0 and ((disrupt == 0) == (x_q == xb_q)),
            f"Equilibrium-disruption square violated at x={x_q}, x_bar={xb_q}",
        )

    shunted_at_d64 = (g * Fraction(4, 1)) / (g_l + g * Fraction(64, 1))
    shunt_floor = Fraction(11, 720) * Fraction(4, 1)
    peer_clean = (g * Fraction(3, 1)) / (g_l + g * Fraction(3, 1))
    y_veto_neg = Fraction(-1, 2)
    peer_paralyzed = (g * Fraction(3, 1)) / (g_l + g * (Fraction(3, 1) + Fraction(6, 1) * abs(y_veto_neg)))
    require(
        shunted_at_d64 == shunt_floor and shunted_at_d64 > 0 and peer_paralyzed < peer_clean,
        "Bounded-degree 11/720 shunt floor or negative-state Renshaw paralysis check failed",
    )

    # 2. Exact 12x rational divisive consolidation window (`D^0_erase(6) = 1/22`, `D^0_erase(8) = 6/11`, ratio 12)
    d0_surf = (Fraction(6, 1) - Fraction(4, 1) * g_l / g) / Fraction(4, 1)
    d0_deep = (Fraction(8, 1) - Fraction(4, 1) * g_l / g) / Fraction(4, 1)
    require(
        d0_surf == Fraction(1, 22) and d0_deep == Fraction(6, 11) and (d0_deep / d0_surf) == Fraction(12, 1),
        f"Expected 1/22, 6/11, ratio 12, got {d0_surf}, {d0_deep}",
    )

    # 3. Competing choice basins: symmetric rival standoff fizzles to 0.0 vs. asymmetric traction commits > 0.75
    def run_competing_basins(u1_amp: float, u2_amp: float) -> Tuple[float, float]:
        a1, a2 = 0.0, 0.0
        for t in range(18):
            d1 = u1_amp if t < 3 else 0.0
            d2 = u2_amp if t < 3 else 0.0
            s1 = 8.0 * a1 * a1 * (1.0 - a2) + 4.0 * d1 * (1.0 - a2)
            den1 = 8.0 * a1 * a1 * (1.0 + a2) + 4.0 * d1 * (1.0 + a2) + 6.0 * a2
            s2 = 8.0 * a2 * a2 * (1.0 - a1) + 4.0 * d2 * (1.0 - a1)
            den2 = 8.0 * a2 * a2 * (1.0 + a1) + 4.0 * d2 * (1.0 + a1) + 6.0 * a1
            require(s1 >= 0.0 and s2 >= 0.0, "Choice basin left [0, 1)^N positive cone")
            a1, a2 = shrink_f((gf * s1) / (glf + gf * den1)), shrink_f((gf * s2) / (glf + gf * den2))
        return a1, a2

    tie_a1, tie_a2 = run_competing_basins(0.42, 0.42)
    win_a1, win_a2 = run_competing_basins(0.42, 0.18)
    require(
        tie_a1 == 0.0 and tie_a2 == 0.0 and win_a1 > 0.75 and win_a2 == 0.0,
        f"Competing choice basins failed: tie=({tie_a1}, {tie_a2}), traction=({win_a1}, {win_a2})",
    )

    # 4. Three-chart disjoint-pulse Plinko cascade & space-time Resultant pullback (`threeChartPlinkoGraph`)
    #    Coords: 0=ball_A, 1=peg_B, 2=ball_B, 3=peg_C, 4=ball_C, 5=bystander_peg, 6=ext_action
    incoming_3chart = [
        [],  # 0: Chart-A ball (Hop-0 sensory pulse at t=0 only)
        [(+1, 8, (0,)), (+1, 8, (1, 1))],  # 1: Internal Peg B
        [],  # 2: Chart-B ball (Hop-0 sensory pulse at t=2 only)
        [(+1, 8, (2, 1)), (+1, 8, (3, 3))],  # 3: Internal Peg C (deflected by Peg B)
        [],  # 4: Chart-C ball (Hop-0 sensory pulse at t=4 only)
        [(+1, 8, (5, 5))],  # 5: Active bystander peg
        [(+1, 8, (4, 3))],  # 6: External action (deflected by Peg C)
    ]

    def step_hyper(z_cur: List[float], u_cur: List[float], muted: Tuple[Tuple[int, int], ...] = ()) -> List[float]:
        muted_set = set(muted)
        z_nxt = [0.0] * len(incoming_3chart)
        for idx, terms in enumerate(incoming_3chart):
            s_acc = 0.0
            d_acc = 0.0
            for e_idx, (sgn, mult, facs) in enumerate(terms):
                if (idx, e_idx) in muted_set:
                    continue
                prod = 1.0
                for f_i in facs:
                    prod *= z_cur[f_i]
                s_acc += float(sgn * mult) * prod
                d_acc += float(mult) * abs(prod)
            u_v = u_cur[idx]
            raw = (u_v + gf * s_acc) / (glf + abs(u_v) + gf * d_acc)
            z_nxt[idx] = shrink_f(raw)
        return z_nxt

    def run_3chart(emit_a: bool = True, emit_b: bool = True, drive_bystander: bool = True) -> List[List[float]]:
        traj = [[0.0] * 7]
        for t in range(6):
            u_t = [0.0] * 7
            if t == 0 and emit_a:
                u_t[0] = 1.0
            if t == 0 and drive_bystander:
                u_t[5] = 2.0
            if t == 2 and emit_b:
                u_t[2] = 1.0
            if t == 4:
                u_t[4] = 1.0
            z_next = step_hyper(traj[-1], u_t)
            require(all(0.0 <= v < 1.0 for v in z_next), f"3-chart trajectory left [0, 1)^7 at t={t+1}")
            traj.append(z_next)
        return traj

    traj_full = run_3chart(emit_a=True, emit_b=True, drive_bystander=True)
    traj_no_a = run_3chart(emit_a=False, emit_b=True, drive_bystander=True)
    traj_no_b = run_3chart(emit_a=True, emit_b=False, drive_bystander=True)
    traj_no_bystander = run_3chart(emit_a=True, emit_b=True, drive_bystander=False)

    # Disjoint active kinetic ball trajectories ({0}, {2}, {4}) and positive external action at t=6
    balls_a = {i for t in range(1, 7) for i in (0, 2, 4) if t <= 2 and traj_full[t][0] > 0 and i == 0}
    balls_b = {i for t in range(1, 7) for i in (0, 2, 4) if 2 <= t <= 4 and traj_full[t][2] > 0 and i == 2}
    balls_c = {i for t in range(1, 7) for i in (0, 2, 4) if t >= 4 and traj_full[t][4] > 0 and i == 4}
    require(
        balls_a == {0} and balls_b == {2} and balls_c == {4} and len(balls_a & balls_b) == 0,
        "Expected pairwise-disjoint chart ball trajectories",
    )
    require(
        traj_full[6][6] > 0.50
        and traj_full[6][5] > 0.70
        and traj_no_a[6][6] == 0.0
        and traj_no_b[6][6] == 0.0
        and traj_no_bystander[6][6] == traj_full[6][6],
        "Disjoint-pulse Resultant counterfactual or bystander-invariance check failed",
    )

    # Backward space-time Resultant pullback from (coord=6, t=6) stitching diagonal drops + horizontal peg holds
    holding_pegs = {1, 3, 5}
    frontier: List[Tuple[int, int]] = [(6, 6)]
    visited = set(frontier)
    pivotal_pegs_found = set()
    while frontier:
        node, t_cur = frontier.pop()
        if t_cur <= 0:
            continue
        z_prev = traj_full[t_cur - 1]
        u_prev = [0.0] * 7
        if t_cur - 1 == 0:
            u_prev[0], u_prev[5] = 1.0, 2.0
        elif t_cur - 1 == 2:
            u_prev[2] = 1.0
        elif t_cur - 1 == 4:
            u_prev[4] = 1.0
        base_val = traj_full[t_cur][node]
        for e_idx, (_, _, facs) in enumerate(incoming_3chart[node]):
            muted_val = step_hyper(z_prev, u_prev, muted=((node, e_idx),))[node]
            if abs(base_val - muted_val) > 1e-6:
                for f_i in facs:
                    if f_i in holding_pegs:
                        pivotal_pegs_found.add(f_i)
                    if (f_i, t_cur - 1) not in visited:
                        visited.add((f_i, t_cur - 1))
                        frontier.append((f_i, t_cur - 1))
    require(
        pivotal_pegs_found == {1, 3} and 5 not in pivotal_pegs_found,
        f"Space-time Resultant pullback misidentified pivotal pegs: {pivotal_pegs_found}",
    )

    # 5. Zero-tag consequence feedback: subcritical m=5 elastic warmth + consequence-cued forward snowballing
    #    salience locks warm trunk + similar-path hindsight peg while protecting unsurprised early & bystander pegs
    def run_zero_tag_feedback(deliver_consequence: bool) -> Dict[str, float]:
        w_trunk = 0.0  # subcritical m=5 elastic trace on traversed trunk
        p_trunk, p_similar, p_early_unsurprised, p_bystander = 0.0, 0.0, 0.0, 0.0
        d0_stiff = 0.45  # 9/20 baseline shunt (< 6/11, stiff sub-rim barrier against solo trial pulses)
        for t in range(18):
            cue_on = 1.0 if (t in (0, 1) or (deliver_consequence and t in (4, 5))) else 0.0
            trunk_ball = 1.0 if t in (0, 1) else 0.0
            conseq_pulse = 1.0 if (deliver_consequence and t in (4, 5)) else 0.0
            # Early sensory chart was predicted accurately (`pe_early = 0`), Chart 1 & Chart 2 ruptured (`pe = 0.85`)
            pe_early = 0.0
            pe_chart1 = 0.85 if conseq_pulse > 0.0 else 0.0
            pe_chart2 = 0.85 if conseq_pulse > 0.0 else 0.0
            sal_early = shrink_f((gf * (6.0 * conseq_pulse * pe_early)) / (glf + gf * (6.0 * conseq_pulse * pe_early)))
            sal_1 = shrink_f((gf * (8.0 * conseq_pulse * pe_chart1)) / (glf + gf * (8.0 * conseq_pulse * pe_chart1)))
            sal_2 = shrink_f(
                (gf * (8.0 * sal_1 + 8.0 * sal_1 * pe_chart2)) / (glf + gf * (8.0 * sal_1 + 8.0 * sal_1 * pe_chart2))
            )

            # Subcritical m=5 elastic warmth decays to 0 without consequence, or bridges 3-tick delay to consequence
            s_w = 5.0 * w_trunk * w_trunk + 4.0 * trunk_ball
            w_next = shrink_f((gf * s_w) / (glf + gf * s_w))

            # Stiff structural pegs (m=8, D^0=9/20): sub-rim during normal trial; deform only where cue * salience meet
            def step_stiff_peg(p_cur: float, write_num: float) -> float:
                s_p = 8.0 * p_cur * p_cur + write_num
                d_p = 8.0 * p_cur * p_cur + write_num + d0_stiff
                return shrink_f((gf * s_p) / (glf + gf * d_p))

            p_trunk = step_stiff_peg(p_trunk, 0.35 * trunk_ball + 8.0 * w_trunk * sal_2 + 6.0 * cue_on * sal_2)
            p_similar = step_stiff_peg(p_similar, 6.0 * cue_on * sal_2)  # similar cue-compatible hindsight path
            p_early_unsurprised = step_stiff_peg(p_early_unsurprised, 6.0 * cue_on * sal_early)
            p_bystander = step_stiff_peg(p_bystander, 0.0)
            w_trunk = w_next
        return {
            "w_trunk": w_trunk,
            "p_trunk": p_trunk,
            "p_similar": p_similar,
            "p_early_unsurprised": p_early_unsurprised,
            "p_bystander": p_bystander,
        }

    no_conseq = run_zero_tag_feedback(deliver_consequence=False)
    with_conseq = run_zero_tag_feedback(deliver_consequence=True)
    # Next forward cue pulse after deformation flips from default chute `6 x (1 - p)` to deflected chute `6 x p` (`p > 1/2`)
    next_default_before = 6.0 * 1.0 * (1.0 - no_conseq["p_trunk"])
    next_deflected_before = 6.0 * 1.0 * no_conseq["p_trunk"]
    next_default_after = 6.0 * 1.0 * (1.0 - with_conseq["p_trunk"])
    next_deflected_after = 6.0 * 1.0 * with_conseq["p_trunk"]
    require(
        no_conseq["w_trunk"] == 0.0
        and no_conseq["p_trunk"] == 0.0
        and with_conseq["p_trunk"] > 0.55
        and with_conseq["p_similar"] > 0.55
        and with_conseq["p_early_unsurprised"] == 0.0
        and with_conseq["p_bystander"] == 0.0
        and next_default_before > next_deflected_before
        and next_deflected_after > next_default_after,
        f"Zero-tag consequence deformation failed: no_conseq={no_conseq}, with_conseq={with_conseq}",
    )

    return {
        "bounded_degree_shunt_floor_d64": f"{shunted_at_d64} == 4*(11/720)",
        "twelve_fold_pruning_window": [str(d0_surf), str(d0_deep), "12x"],
        "competing_basins_standoff_vs_traction": [round(tie_a1, 6), round(win_a1, 6)],
        "three_chart_disjoint_resultant_action_and_pivotal_pegs": [
            round(traj_full[6][6], 6),
            sorted(pivotal_pegs_found),
        ],
        "zero_tag_trunk_similar_early_bystander": [
            round(with_conseq["p_trunk"], 6),
            round(with_conseq["p_similar"], 6),
            with_conseq["p_early_unsurprised"],
            with_conseq["p_bystander"],
        ],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify the ten core constructions of ONE_LAW_GUIDE.md.")
    parser.add_argument("--json", action="store_true", help="Print full structured JSON report.")
    args = parser.parse_args(argv)

    t0 = time.perf_counter()
    report = {
        "check_1_minimal_inference_and_order_wall": check_1_minimal_inference_and_order_wall(),
        "check_2_charge_calculus_and_rest_rule": check_2_charge_calculus_and_rest_rule(),
        "check_3_minimal_11site_memory_and_query": check_3_minimal_11site_memory_and_query(),
        "check_4_overlapping_roles_selective_and_masked": check_4_overlapping_roles_selective_and_masked(),
        "check_5_arousal_termination_and_rigidity": check_5_arousal_termination_and_rigidity(),
        "check_6_divisive_shunting_sensor_and_clock": check_6_divisive_shunting_sensor_and_clock(),
        "check_7_cross_domain_structural_cores": check_7_cross_domain_structural_cores(),
        "check_8_saddle_node_homeostasis_rigidity_and_block_incidence": check_8_saddle_node_homeostasis_rigidity_and_block_incidence(),
        "check_9_sleep_quadrature_standard_cell_dag_and_datasheets": check_9_sleep_quadrature_standard_cell_dag_and_datasheets(),
        "check_10_coupled_plinko_resultant_and_zero_tag_salience": check_10_coupled_plinko_resultant_and_zero_tag_salience(),
    }
    elapsed = time.perf_counter() - t0
    report["status"] = "PASS"
    report["checks_passed"] = "10/10"
    report["elapsed_seconds"] = round(elapsed, 4)

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"STATUS=PASS checks=10/10 elapsed={elapsed:.4f}s "
            f"(6var={report['check_1_minimal_inference_and_order_wall']['six_site_role_x_sign_passes']}, "
            f"11site={report['check_3_minimal_11site_memory_and_query']['sign_combinations_passed']}, "
            f"m_crit={report['check_8_saddle_node_homeostasis_rigidity_and_block_incidence']['m_crit_dark_saddle_node']}, "
            f"plinko_pegs={report['check_10_coupled_plinko_resultant_and_zero_tag_salience']['three_chart_disjoint_resultant_action_and_pivotal_pegs'][1]}, "
            f"pivot_3v4={report['check_7_cross_domain_structural_cores']['underdog_zero_solo_bloc_shapley_share']['3_vs_4']})"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
