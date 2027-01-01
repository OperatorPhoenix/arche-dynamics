"""arche_dynamics/phase_and_semiconjugacy.py -- Canonical Positive-Shrinkage Phase Diagrams,
Quorum Margin Ceilings, Broken-Symmetry Convergence & Multi-Rate Semiconjugacy Spans.

Executable dual-arithmetic (`fractions.Fraction` + IEEE-754 `float32`) companion to
`Arche.Phase.CTS01_05_PhaseAndQuorum` (`CTS_01`..`CTS_05`):
  - `CTS_01`: Exact `Delta(tau) = 1 + 8 * tau` positive-shrinkage saddle-node phase diagram,
    derivative-free polynomial factorization check, and rate-invariant survival / finite-step
    zero extinction (`cts01a_positive_tau_multirate_saddle_node_phase_diagram`,
    `cts01b_positive_tau_subcritical_finite_time_zero_extinction`),
  - `CTS_02`: Quiet-origin micro-noise attraction coexisting bistably with all-time finite-amplitude
    `M`-phase travelling waves under `tau > 0` (`cts02_positive_tau_excitable_ring_bistability`),
  - `CTS_03`: Universal 1-hop arity-`<= d` quorum margin ceiling `<= (d / (K - d)) * tau` and
    `tau = 0` multi-hop `ceil(log_d K)` depth wall (`cts03a_universal_one_hop_quorum_margin_ceiling`,
    `cts03b_multihop_zero_leak_quorum_depth_lower_bound`),
  - `CTS_04`: Symmetry-obstruction vs. 1-tick broken-symmetry TDMA slot crystallization and
    fair asynchronous BFT convergence from conflicting honest states (`cts04a_*`, `cts04b_*`),
  - `CTS_05`: Multi-rate cross-domain equitable semiconjugacy spans (`N_A != N_B`) and
    summary-fingerprint collision vs. 1-step `CEGAR` refinement (`cts05a_*`, `cts05b_*`).

Standalone ARCHĒ (`arche_dynamics`) module: Python stdlib + NumPy only,
zero bare `assert`s (`-B -O`-safe).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
from typing import Any, Callable, Sequence

import numpy as np

from .readout import recon_step_exact, recon_step_f32, shrink_tau_exact
from .schema import (
    F32,
    GL_EXACT,
    G_EXACT,
    OneLawCSR,
    OneLawTermExact,
    TAU_EXACT,
    build_csr_from_incoming,
    theia_check,
)


# ---------------------------------------------------------------------------
# §1. CTS_01 — Exact Positive-Shrinkage (`Delta(tau) = 1 + 8*tau`) Phase Curve
# ---------------------------------------------------------------------------


def saddle_node_phase_boundary(
    m_s: float,
    tau: float,
    *,
    g: float = 11.0 / 32.0,
    g_l: float = 0.5,
) -> dict[str, float]:
    """Closed-form positive-shrinkage saddle-node boundary `z*(tau)` and `c*(m_s, tau)` (`CTS_01a`)."""
    theia_check(m_s > 0.0, "CTS01-MS", f"m_s must be > 0, got {m_s}")
    theia_check(0.0 <= tau < 1.0, "CTS01-TAU", f"tau must be in [0, 1), got {tau}")
    theia_check(g > 0.0 and g_l > 0.0, "CTS01-GAIN", f"g={g}, g_l={g_l} must be > 0")
    disc = 1.0 + 8.0 * tau
    z_star = (1.0 - 4.0 * tau + math.sqrt(disc)) / 4.0
    c_star = m_s * (z_star * z_star) * (1.0 - tau - z_star) / (z_star + tau)
    c_star_tau0 = m_s / 4.0
    c_leak = g_l / g
    return {
        "m_s": float(m_s),
        "tau": float(tau),
        "discriminant": float(disc),
        "z_star": float(z_star),
        "c_star": float(c_star),
        "c_star_tau0": float(c_star_tau0),
        "downward_c_shift": float(c_star_tau0 - c_star),
        "d_ext_star": float(c_star - c_leak),
        "d_ext_star_tau0": float(c_star_tau0 - c_leak),
    }


def _exact_rational_sqrt(val: Fraction) -> Fraction:
    theia_check(val >= 0, "SQRT-NEG", f"Expected non-negative rational, got {val}")
    num_rt = math.isqrt(val.numerator)
    den_rt = math.isqrt(val.denominator)
    theia_check(
        num_rt * num_rt == val.numerator and den_rt * den_rt == val.denominator,
        "SQRT-NON-SQUARE",
        f"1 + 8*tau = {val} is not a rational square; use saddle_node_phase_boundary for general float tau",
    )
    return Fraction(num_rt, den_rt)


def saddle_node_phase_boundary_exact(
    m_s: Fraction,
    tau: Fraction,
    *,
    probe_z_grid: Sequence[Fraction] = (),
) -> dict[str, Any]:
    """Exact-`Fraction` `Delta(tau) = 1 + 8*tau` saddle-node verifier when `1 + 8*tau` is a rational square."""
    ms_q = Fraction(m_s)
    tau_q = Fraction(tau)
    theia_check(ms_q > 0, "CTS01-EXACT-MS", f"m_s must be > 0, got {ms_q}")
    theia_check(Fraction(0, 1) <= tau_q < Fraction(1, 1), "CTS01-EXACT-TAU", f"tau out of [0, 1): {tau_q}")
    disc = Fraction(1, 1) + Fraction(8, 1) * tau_q
    sq = _exact_rational_sqrt(disc)
    z_star = (Fraction(1, 1) - Fraction(4, 1) * tau_q + sq) / Fraction(4, 1)
    c_star = ms_q * (z_star * z_star * (Fraction(1, 1) - tau_q - z_star)) / (z_star + tau_q)
    quad_res = (
        Fraction(2, 1) * z_star * z_star
        - (Fraction(1, 1) - Fraction(4, 1) * tau_q) * z_star
        - Fraction(2, 1) * tau_q * (Fraction(1, 1) - tau_q)
    )
    theia_check(quad_res == 0, "CTS01-QUAD-RES", f"Tangency quadratic residual {quad_res} != 0")

    factor_residuals: list[Fraction] = []
    for z_raw in probe_z_grid:
        z_q = Fraction(z_raw)
        theia_check(z_q > 0, "CTS01-Z-POS", f"probe z must be > 0, got {z_q}")
        lhs = (
            z_star * z_star * (Fraction(1, 1) - tau_q - z_star) * (z_q + tau_q)
            - z_q * z_q * (Fraction(1, 1) - tau_q - z_q) * (z_star + tau_q)
        )
        rhs = (z_q - z_star) ** 2 * (
            (z_star + tau_q) * z_q + tau_q * (Fraction(1, 1) - tau_q - z_star)
        )
        factor_residuals.append(lhs - rhs)
        c_z = ms_q * (z_q * z_q * (Fraction(1, 1) - tau_q - z_q)) / (z_q + tau_q)
        theia_check(c_z <= c_star, "CTS01-MAX-VIOLATION", f"cCurve({z_q})={c_z} > cStar={c_star}")

    return {
        "discriminant": disc,
        "sqrt_discriminant": sq,
        "z_star": z_star,
        "c_star": c_star,
        "c_star_tau0": ms_q / Fraction(4, 1),
        "quadratic_residual": quad_res,
        "max_factorization_residual": max((abs(r) for r in factor_residuals), default=Fraction(0, 1)),
    }


def latch_leaky_step_exact(
    m_s: Fraction,
    c: Fraction,
    tau: Fraction,
    r: Fraction,
    z: Fraction,
) -> Fraction:
    """Single multi-rate leaky latch step in exact `Fraction` arithmetic (`latchLeakyStep`)."""
    y = (m_s * z * z) / (c + m_s * z * z)
    return (Fraction(1, 1) - r) * z + r * shrink_tau_exact(tau, y)


def rollout_multirate_latch_exact(
    m_s: Fraction,
    c: Fraction,
    tau: Fraction,
    r: Fraction,
    z0: Fraction,
    ticks: int,
) -> list[Fraction]:
    """Bounded exact-`Fraction` rollout (`ticks <= 12`) of `latchLeakyStep`."""
    theia_check(0 <= ticks <= 12, "CTS01-TICKS", f"Exact Fraction rollout ticks must be in 0..12, got {ticks}")
    theia_check(Fraction(0, 1) < r <= Fraction(1, 1), "CTS01-RATE", f"Rate r must be in (0, 1], got {r}")
    traj = [Fraction(z0)]
    cur = Fraction(z0)
    for _ in range(ticks):
        cur = latch_leaky_step_exact(m_s, c, tau, r, cur)
        traj.append(cur)
    return traj


def rollout_multirate_latch_f32(
    m_s: float,
    c: float,
    tau: float,
    r: float,
    z0: float,
    ticks: int,
) -> np.ndarray:
    """Fast IEEE-754 `float32` rollout of `latchLeakyStep` across arbitrary horizons."""
    theia_check(ticks >= 0, "CTS01-F32-TICKS", f"ticks must be >= 0, got {ticks}")
    ms32 = F32(m_s)
    c32 = F32(c)
    tau32 = F32(tau)
    r32 = F32(r)
    omr32 = F32(F32(1.0) - r32)
    out = np.zeros(ticks + 1, dtype=np.float32)
    cur = F32(z0)
    out[0] = cur
    for t in range(ticks):
        num = F32(ms32 * F32(cur * cur))
        y = F32(num / F32(c32 + num))
        if y > tau32:
            sh = F32(y - tau32)
        elif y < F32(-tau32):
            sh = F32(y + tau32)
        else:
            sh = F32(0.0)
        cur = F32(F32(omr32 * cur) + F32(r32 * sh))
        out[t + 1] = cur
    return out


# ---------------------------------------------------------------------------
# §2. CTS_02 — Multi-Rate Leaky Hypergraph Rollout & Excitable Bistable Rings
# ---------------------------------------------------------------------------


def leaky_step_exact(
    incoming: Sequence[Sequence[OneLawTermExact]],
    z_prev: Sequence[Fraction],
    r_vec: Sequence[Fraction],
    u_full: Sequence[Fraction] | None = None,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> list[Fraction]:
    """Multi-rate leaky One-Law hypergraph step (`ol1LeakyStep`) in exact `Fraction` arithmetic."""
    n = len(incoming)
    theia_check(len(r_vec) == n, "LEAKY-R-LEN", f"len(r_vec)={len(r_vec)} != {n}")
    base = recon_step_exact(incoming, z_prev, u_full, g=g, g_l=g_l, tau=tau)["z_recon"]
    out: list[Fraction] = []
    for i in range(n):
        ri = Fraction(r_vec[i])
        out.append((Fraction(1, 1) - ri) * Fraction(z_prev[i]) + ri * base[i])
    return out


def rollout_leaky_exact(
    incoming: Sequence[Sequence[OneLawTermExact]],
    z0: Sequence[Fraction],
    r_vec: Sequence[Fraction],
    ticks: int,
    *,
    u_seq: Sequence[Sequence[Fraction]] | None = None,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> list[list[Fraction]]:
    """Bounded exact-`Fraction` multi-rate rollout (`ticks <= 12`)."""
    theia_check(0 <= ticks <= 12, "LEAKY-TICKS", f"Exact Fraction ticks must be in 0..12, got {ticks}")
    cur = [Fraction(x) for x in z0]
    traj = [list(cur)]
    for t in range(ticks):
        ut = None if u_seq is None else u_seq[t]
        cur = leaky_step_exact(incoming, cur, r_vec, ut, g=g, g_l=g_l, tau=tau)
        traj.append(list(cur))
    return traj


def rollout_leaky_f32(
    csr: OneLawCSR,
    z0: np.ndarray,
    r_vec: np.ndarray,
    ticks: int,
    *,
    u_seq: np.ndarray | None = None,
    g: np.float32 = F32(11.0 / 32.0),
    g_l: np.float32 = F32(0.5),
    tau: np.float32 = F32(1.0 / 1048576.0),
) -> np.ndarray:
    """IEEE-754 `float32` multi-rate leaky rollout on `OneLawCSR`."""
    n = csr.n_coords
    r32 = np.ascontiguousarray(r_vec, dtype=np.float32)
    omr32 = (np.float32(1.0) - r32).astype(np.float32)
    cur = np.ascontiguousarray(z0, dtype=np.float32).copy()
    theia_check(cur.shape == (n,) and r32.shape == (n,), "LEAKY-F32-SHAPE", "Shape mismatch")
    out = np.zeros((ticks + 1, n), dtype=np.float32)
    out[0] = cur
    for t in range(ticks):
        ut = None if u_seq is None else u_seq[t]
        nxt = recon_step_f32(csr, cur, ut, g=g, g_l=g_l, tau=tau)["z_recon"]
        cur = (omr32 * cur + r32 * nxt).astype(np.float32)
        out[t + 1] = cur
    return out


def build_excitable_ring(
    m_phases: int,
    m_exc: int = 8,
) -> tuple[list[list[OneLawTermExact]], OneLawCSR]:
    """Build `excitableRingGraph M m_exc` (`CTS_02`)."""
    theia_check(m_phases >= 2, "CTS02-M", f"m_phases must be >= 2, got {m_phases}")
    incoming: list[list[OneLawTermExact]] = []
    for i in range(m_phases):
        prev_i = (i + m_phases - 1) % m_phases
        incoming.append([OneLawTermExact(1, int(m_exc), (prev_i, prev_i))])
    csr = build_csr_from_incoming(m_phases, incoming, name=f"excitable_ring_M{m_phases}")
    return incoming, csr


# ---------------------------------------------------------------------------
# §3. CTS_03 — Universal 1-Hop Quorum Margin Ceiling & Multi-Hop Depth Wall
# ---------------------------------------------------------------------------


def one_hop_quorum_margin_ceiling(d_arity: int, k_quorum: int, tau: Fraction) -> Fraction:
    """Universal `(d / (K - d)) * tau` 1-hop positive-cone quorum ceiling (`CTS_03a`)."""
    theia_check(0 <= d_arity < k_quorum, "CTS03-ARITY", f"Need 0 <= d < K, got d={d_arity}, K={k_quorum}")
    theia_check(tau >= 0, "CTS03-TAU", f"tau must be >= 0, got {tau}")
    return Fraction(d_arity, k_quorum - d_arity) * Fraction(tau)


def audit_one_hop_quorum_margin_exact(
    incoming: Sequence[Sequence[OneLawTermExact]],
    quorum_indices: Sequence[int],
    out_idx: int,
    d_arity: int,
    z_all: Sequence[Fraction],
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
    required_margin: Fraction | None = None,
) -> dict[str, Any]:
    """Audit a 1-hop arity-`<= d` positive-cone quorum circuit against `CTS_03a`."""
    q_set = sorted(set(int(q) for q in quorum_indices))
    k_card = len(q_set)
    theia_check(0 <= d_arity < k_card, "CTS03-AUDIT-DK", f"Need d={d_arity} < K={k_card}")
    for e in incoming[out_idx]:
        theia_check(e.sign >= 0, "CTS03-POS-CONE", "Negative hyperedge forbidden in positive-cone quorum")
        if e.sign == 1:
            touched = len(set(e.factors).intersection(q_set))
            theia_check(
                touched <= d_arity,
                "CTS03-EDGE-ARITY",
                f"Excitatory edge touches {touched} > d={d_arity} quorum coords",
            )

    z_vec = [Fraction(x) for x in z_all]
    drop_outputs: dict[int, Fraction] = {}
    for q in q_set:
        z_drop = [Fraction(0, 1) if idx == q else z_vec[idx] for idx in range(len(incoming))]
        drop_outputs[q] = recon_step_exact(incoming, z_drop, g=g, g_l=g_l, tau=tau)["z_recon"][out_idx]
        theia_check(
            drop_outputs[q] == 0,
            "CTS03-DROP-LEAK",
            f"Single-drop q={q} leaked non-zero output {drop_outputs[q]}",
        )

    full_out = recon_step_exact(incoming, z_vec, g=g, g_l=g_l, tau=tau)["z_recon"][out_idx]
    ceiling = one_hop_quorum_margin_ceiling(d_arity, k_card, tau)
    theia_check(
        full_out <= ceiling,
        "CTS03-CEILING-BREACH",
        f"1-hop output {full_out} exceeded theorem ceiling {ceiling}",
    )
    if required_margin is not None:
        theia_check(
            full_out >= Fraction(required_margin),
            "CTS03-MARGIN-REFUSED",
            f"1-hop arity-{d_arity} output {full_out} <= ceiling {ceiling} cannot meet required margin {required_margin}",
        )
    return {
        "k_quorum": k_card,
        "d_arity": d_arity,
        "full_output": full_out,
        "ceiling": ceiling,
        "all_drops_zero": True,
    }


# ---------------------------------------------------------------------------
# §4. CTS_04 — Broken-Symmetry TDMA Contention Ring & Conflicting-Honest BFT
# ---------------------------------------------------------------------------


def build_tdma_contention_ring(
    m_phases: int,
    m_exc: int = 8,
    m_sh: int = 16,
) -> tuple[list[list[OneLawTermExact]], OneLawCSR]:
    """Build `tdmaContentionRing M m_exc m_sh` (`CTS_04a`)."""
    theia_check(m_phases >= 2, "CTS04-M", f"m_phases must be >= 2, got {m_phases}")
    incoming: list[list[OneLawTermExact]] = []
    for i in range(m_phases):
        prev_i = (i + m_phases - 1) % m_phases
        terms = [OneLawTermExact(1, int(m_exc), (prev_i, prev_i))]
        for k in range(m_phases):
            if k != prev_i:
                terms.append(OneLawTermExact(0, int(m_sh), (k, k)))
        incoming.append(terms)
    csr = build_csr_from_incoming(m_phases, incoming, name=f"tdma_contention_ring_M{m_phases}")
    return incoming, csr


def simulate_async_bft_conflicting_honest_exact(
    incoming: Sequence[Sequence[OneLawTermExact]],
    z0: Sequence[Fraction],
    schedule_active: Sequence[Sequence[bool]],
    schedule_rates: Sequence[Sequence[Fraction]],
    byzantine_drive: Sequence[Sequence[Fraction]],
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> list[list[Fraction]]:
    """Exact-`Fraction` asynchronous BFT rollout (`ol1AsyncIter`, `ticks <= 12`, `CTS_04b`)."""
    ticks = len(schedule_active)
    theia_check(0 <= ticks <= 12, "CTS04B-TICKS", f"Exact Fraction ticks must be in 0..12, got {ticks}")
    n = len(incoming)
    cur = [Fraction(x) for x in z0]
    traj = [list(cur)]
    for t in range(ticks):
        sync_next = recon_step_exact(incoming, cur, byzantine_drive[t], g=g, g_l=g_l, tau=tau)["z_recon"]
        nxt: list[Fraction] = []
        for i in range(n):
            if schedule_active[t][i]:
                ri = Fraction(schedule_rates[t][i])
                nxt.append((Fraction(1, 1) - ri) * cur[i] + ri * sync_next[i])
            else:
                nxt.append(cur[i])
        cur = nxt
        traj.append(list(cur))
    return traj


# ---------------------------------------------------------------------------
# §5. CTS_05 — Multi-Rate Semiconjugacy Span & Summary Collision vs. CEGAR
# ---------------------------------------------------------------------------


def verify_multirate_equitable_span_exact(
    incoming_a: Sequence[Sequence[OneLawTermExact]],
    pi_a: Sequence[int],
    incoming_b: Sequence[Sequence[OneLawTermExact]],
    pi_b: Sequence[int],
    incoming_0: Sequence[Sequence[OneLawTermExact]],
    r0: Sequence[Fraction],
    z0_macro: Sequence[Fraction],
    ticks: int = 8,
    *,
    u0_seq: Sequence[Sequence[Fraction]] | None = None,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Verify `0`-drift multi-rate trajectory alignment across unequal dimensions `N_A != N_B` (`CTS_05a`)."""
    theia_check(1 <= ticks <= 12, "CTS05A-TICKS", f"ticks must be in 1..12, got {ticks}")
    na = len(incoming_a)
    nb = len(incoming_b)
    k_mac = len(incoming_0)
    theia_check(len(pi_a) == na and len(pi_b) == nb and len(r0) == k_mac, "CTS05A-LEN", "Projection size mismatch")

    ra = [Fraction(r0[pi_a[i]]) for i in range(na)]
    rb = [Fraction(r0[pi_b[i]]) for i in range(nb)]
    za0 = [Fraction(z0_macro[pi_a[i]]) for i in range(na)]
    zb0 = [Fraction(z0_macro[pi_b[i]]) for i in range(nb)]
    ua_seq = None if u0_seq is None else [[Fraction(ut[pi_a[i]]) for i in range(na)] for ut in u0_seq]
    ub_seq = None if u0_seq is None else [[Fraction(ut[pi_b[i]]) for i in range(nb)] for ut in u0_seq]

    traj_0 = rollout_leaky_exact(incoming_0, z0_macro, r0, ticks, u_seq=u0_seq, g=g, g_l=g_l, tau=tau)
    traj_a = rollout_leaky_exact(incoming_a, za0, ra, ticks, u_seq=ua_seq, g=g, g_l=g_l, tau=tau)
    traj_b = rollout_leaky_exact(incoming_b, zb0, rb, ticks, u_seq=ub_seq, g=g, g_l=g_l, tau=tau)

    max_drift_a = Fraction(0, 1)
    max_drift_b = Fraction(0, 1)
    max_cross_drift = Fraction(0, 1)
    for t in range(ticks + 1):
        for i_a in range(na):
            d_a = abs(traj_a[t][i_a] - traj_0[t][pi_a[i_a]])
            if d_a > max_drift_a:
                max_drift_a = d_a
        for i_b in range(nb):
            d_b = abs(traj_b[t][i_b] - traj_0[t][pi_b[i_b]])
            if d_b > max_drift_b:
                max_drift_b = d_b
        for i_a in range(na):
            for i_b in range(nb):
                if pi_a[i_a] == pi_b[i_b]:
                    d_ab = abs(traj_a[t][i_a] - traj_b[t][i_b])
                    if d_ab > max_cross_drift:
                        max_cross_drift = d_ab

    theia_check(
        max_drift_a == 0 and max_drift_b == 0 and max_cross_drift == 0,
        "CTS05A-SPAN-DRIFT",
        f"Non-zero span drift detected: dA={max_drift_a}, dB={max_drift_b}, dAB={max_cross_drift}",
    )
    return {
        "n_a": na,
        "n_b": nb,
        "k_macro": k_mac,
        "ticks": ticks,
        "max_drift_a": max_drift_a,
        "max_drift_b": max_drift_b,
        "max_cross_drift": max_cross_drift,
        "traj_0": traj_0,
    }


def build_summary_collision_chain_and_fork(
    n_coords: int = 4,
    m_w: int = 8,
) -> tuple[list[list[OneLawTermExact]], list[list[OneLawTermExact]], OneLawCSR, OneLawCSR]:
    """Build `summaryCollisionChain` and `summaryCollisionFork` (`N >= 4`, `CTS_05b`)."""
    theia_check(n_coords >= 4, "CTS05B-N", f"n_coords must be >= 4, got {n_coords}")
    inc_chain: list[list[OneLawTermExact]] = [[] for _ in range(n_coords)]
    inc_chain[1] = [OneLawTermExact(1, int(m_w), (0,))]
    inc_chain[2] = [OneLawTermExact(1, int(m_w), (1,))]
    inc_chain[3] = [OneLawTermExact(1, int(m_w), (3, 3)), OneLawTermExact(0, int(m_w), (2,))]

    inc_fork: list[list[OneLawTermExact]] = [[] for _ in range(n_coords)]
    inc_fork[1] = [OneLawTermExact(1, int(m_w), (0,))]
    inc_fork[2] = [OneLawTermExact(1, int(m_w), (0,))]
    inc_fork[3] = [OneLawTermExact(1, int(m_w), (3, 3)), OneLawTermExact(0, int(m_w), (1,))]

    csr_chain = build_csr_from_incoming(n_coords, inc_chain, name=f"summary_collision_chain_N{n_coords}")
    csr_fork = build_csr_from_incoming(n_coords, inc_fork, name=f"summary_collision_fork_N{n_coords}")
    return inc_chain, inc_fork, csr_chain, csr_fork


def summary_histogram_fingerprint(incoming: Sequence[Sequence[OneLawTermExact]]) -> dict[str, Any]:
    """Coarse structural summary histogram matching per-node degree and `(sign, arity, mult)` counts."""
    in_degrees = tuple(len(row) for row in incoming)
    edge_hist: dict[tuple[int, int, int], int] = {}
    self_loops = 0
    for idx, row in enumerate(incoming):
        for e in row:
            key = (int(e.sign), len(e.factors), int(e.mult))
            edge_hist[key] = edge_hist.get(key, 0) + 1
            if idx in e.factors:
                self_loops += 1
    return {
        "n_coords": len(incoming),
        "in_degrees": in_degrees,
        "edge_histogram": tuple(sorted(edge_hist.items())),
        "self_loops": self_loops,
    }


def cegar_refine_step(
    ops: Sequence[Callable[[Sequence[Fraction]], Sequence[Fraction]]],
    q_obs: Callable[[Sequence[Fraction]], Any],
    state: Sequence[Fraction],
) -> tuple[Any, tuple[Any, ...]]:
    """Executable Moore / `CEGAR` quotient refinement step (`cegarRefineStep`)."""
    return (q_obs(state), tuple(q_obs(op(state)) for op in ops))


# ---------------------------------------------------------------------------
# §6. CTS_06 — Fractional-Rate Positive Floor vs. Exact `(1 - r)^d` Deadzone Tail
# ---------------------------------------------------------------------------


def audit_subcritical_rate_extinction_exact(
    m_s: Fraction,
    c: Fraction,
    tau: Fraction,
    r: Fraction,
    z0: Fraction,
    ticks: int = 12,
    *,
    require_exact_zero: bool = False,
) -> dict[str, Any]:
    """Audit rate-dependent subcritical decay (`r = 1` finite-step `0` vs. `0 < r < 1` positive geometric tail)."""
    ms_q, c_q, tau_q, r_q, z0_q = Fraction(m_s), Fraction(c), Fraction(tau), Fraction(r), Fraction(z0)
    theia_check(ms_q > 0 and c_q > 0 and tau_q > 0, "CTS06-POS", "m_s, c, tau must be > 0")
    theia_check(Fraction(0, 1) < r_q <= Fraction(1, 1), "CTS06-RATE", f"r must be in (0, 1], got {r_q}")
    theia_check(Fraction(0, 1) < z0_q <= Fraction(1, 1), "CTS06-Z0", f"z0 must be in (0, 1], got {z0_q}")
    traj = rollout_multirate_latch_exact(ms_q, c_q, tau_q, r_q, z0_q, ticks=ticks)
    omr = Fraction(1, 1) - r_q

    first_deadzone_tick: int | None = None
    for t, zt in enumerate(traj):
        floor_t = (omr ** t) * z0_q
        if not (zt >= floor_t):
            theia_check(False, "CTS06-FLOOR", f"z_t fell below (1-r)^t z0 at t={t}")
        if r_q < Fraction(1, 1) and not (zt > 0):
            theia_check(False, "CTS06-STRICT-POS", f"Fractional-rate latch hit 0 at finite t={t}")
        if first_deadzone_tick is None and ms_q * zt * zt <= tau_q * (c_q + ms_q * zt * zt):
            first_deadzone_tick = t

    max_tail_residual = Fraction(0, 1)
    if first_deadzone_tick is not None:
        z_anchor = traj[first_deadzone_tick]
        for d in range(ticks - first_deadzone_tick + 1):
            res = abs(traj[first_deadzone_tick + d] - (omr ** d) * z_anchor)
            if res > max_tail_residual:
                max_tail_residual = res
        if max_tail_residual != 0:
            theia_check(False, "CTS06-TAIL-RES", "Non-zero geometric tail residual")

    hit_exact_zero = any(z == 0 for z in traj)
    if require_exact_zero and not hit_exact_zero:
        theia_check(
            False,
            "CTS06-FRACTIONAL-RATE-NO-FINITE-EXTINCTION",
            f"r={r_q} < 1 cannot reach exact 0 in finite ticks={ticks} (final z > 0: {traj[-1] > 0})",
        )
    return {
        "r": r_q,
        "first_deadzone_tick": first_deadzone_tick,
        "hit_exact_zero": hit_exact_zero,
        "max_tail_residual": max_tail_residual,
        "final_z": traj[-1],
    }


# ---------------------------------------------------------------------------
# §7. CTS_07 — Single-Graph `(2f + 1)`-Quorum BFT & `3f + 1` Abstention Converse
# ---------------------------------------------------------------------------


def build_single_graph_bft_quorum(
    n_nodes: int,
    f_byz: int,
    m_q: int = 16,
) -> tuple[list[list[OneLawTermExact]], OneLawCSR | None]:
    """Build ONE explicit `bftQuorumHypergraph N (2f + 1) m_q` (`CTS_07`)."""
    q_size = 2 * int(f_byz) + 1
    theia_check(n_nodes >= q_size >= 1, "CTS07-N", f"Need N={n_nodes} >= 2f+1={q_size}")
    combos = list(itertools.combinations(range(n_nodes), q_size))
    terms = [OneLawTermExact(1, int(m_q), tuple(fs)) for fs in combos]
    incoming = [list(terms) for _ in range(n_nodes)]
    csr = (
        build_csr_from_incoming(n_nodes, incoming, name=f"bft_quorum_N{n_nodes}_q{q_size}")
        if q_size <= 3
        else None
    )
    return incoming, csr


# ---------------------------------------------------------------------------
# §8. CTS_08 — Transverse Off-Diagonal Fiber Sync vs. Decoupled Fiber Split
# ---------------------------------------------------------------------------


def verify_shared_wiring_off_diagonal_sync_exact(
    incoming_a: Sequence[Sequence[OneLawTermExact]],
    pi_a: Sequence[int],
    incoming_0: Sequence[Sequence[OneLawTermExact]],
    r0: Sequence[Fraction],
    z_a0_unsynced: Sequence[Fraction],
    ticks: int = 6,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Verify exact `(1 - r_0(k))^t` transverse contraction from arbitrary off-diagonal micro-states (`CTS_08a`)."""
    theia_check(1 <= ticks <= 12, "CTS08A-TICKS", f"ticks must be in 1..12, got {ticks}")
    na = len(incoming_a)
    for i in range(na):
        for j in range(i + 1, na):
            if pi_a[i] == pi_a[j]:
                theia_check(
                    list(incoming_a[i]) == list(incoming_a[j]),
                    "CTS08A-SHARED-WIRING",
                    f"Intra-fiber nodes {i}, {j} do not share incoming wiring",
                )
    r_a = [Fraction(r0[pi_a[i]]) for i in range(na)]
    traj_a = rollout_leaky_exact(incoming_a, z_a0_unsynced, r_a, ticks, g=g, g_l=g_l, tau=tau)

    max_transverse_res = Fraction(0, 1)
    for t in range(ticks + 1):
        for i in range(na):
            for j in range(i + 1, na):
                if pi_a[i] == pi_a[j]:
                    expected_diff = ((Fraction(1, 1) - Fraction(r0[pi_a[i]])) ** t) * (
                        Fraction(z_a0_unsynced[i]) - Fraction(z_a0_unsynced[j])
                    )
                    actual_diff = traj_a[t][i] - traj_a[t][j]
                    res = abs(actual_diff - expected_diff)
                    if res > max_transverse_res:
                        max_transverse_res = res

    theia_check(max_transverse_res == 0, "CTS08A-TRANSVERSE-RES", f"Residual {max_transverse_res} != 0")

    # Also verify `r = 1` 1-tick collapse onto exact `G_0` macro trajectory from `t = 1` onward!
    sec = {pi_a[i]: i for i in range(na)}
    r_unit_a = [Fraction(1, 1)] * na
    r_unit_0 = [Fraction(1, 1)] * len(incoming_0)
    tr_unit_a = rollout_leaky_exact(incoming_a, z_a0_unsynced, r_unit_a, ticks, g=g, g_l=g_l, tau=tau)
    z1_mac = [tr_unit_a[1][sec[k]] for k in range(len(incoming_0))]
    tr_unit_0 = rollout_leaky_exact(incoming_0, z1_mac, r_unit_0, ticks - 1, g=g, g_l=g_l, tau=tau)
    max_macro_res = Fraction(0, 1)
    for t in range(ticks):
        for i in range(na):
            res_m = abs(tr_unit_a[t + 1][i] - tr_unit_0[t][pi_a[i]])
            if res_m > max_macro_res:
                max_macro_res = res_m
    theia_check(max_macro_res == 0, "CTS08A-MACRO-COLLAPSE", f"Macro projection drift {max_macro_res} != 0")
    return {
        "max_transverse_residual": max_transverse_res,
        "max_unit_rate_macro_residual": max_macro_res,
    }


def build_decoupled_twin_and_macro_latch(
    m_s: int = 8,
) -> tuple[list[list[OneLawTermExact]], list[list[OneLawTermExact]]]:
    """Build `decoupledTwinLatches` (`N=2`) and `singleMacroLatch` (`K=1`) (`CTS_08b`)."""
    inc_2 = [[OneLawTermExact(1, int(m_s), (0, 0))], [OneLawTermExact(1, int(m_s), (1, 1))]]
    inc_1 = [[OneLawTermExact(1, int(m_s), (0, 0))]]
    return inc_2, inc_1


# ---------------------------------------------------------------------------
# §9. CTS_09 — End-to-End Physical Positive-Cone Arity-2 Minsky Compiler
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class MinskyInstr:
    """2-Counter Minsky instruction (`op` in `{'halt', 'inc', 'dec_jz'}`, `counter` in `{0, 1}`)."""

    op: str
    counter: int = 0
    q_next: int = 0
    q_zero: int = 0


def minsky_step_reference(program: Sequence[MinskyInstr], cfg: tuple[int, int, int]) -> tuple[int, int, int]:
    """Unbounded mathematical step `(pc, c0, c1) -> (pc', c0', c1')` (`r59_minskyStep`)."""
    pc, c0, c1 = int(cfg[0]), int(cfg[1]), int(cfg[2])
    ins = program[pc]
    if ins.op == "halt":
        return (pc, c0, c1)
    if ins.op == "inc":
        return (ins.q_next, c0 + 1, c1) if ins.counter == 0 else (ins.q_next, c0, c1 + 1)
    if ins.op == "dec_jz":
        if ins.counter == 0:
            return (ins.q_next, c0 - 1, c1) if c0 > 0 else (ins.q_zero, 0, c1)
        return (ins.q_next, c0, c1 - 1) if c1 > 0 else (ins.q_zero, c0, 0)
    raise ValueError(f"Unknown Minsky op {ins.op!r}")


def compile_minsky_hypergraph(
    capacity_d: int,
    program: Sequence[MinskyInstr],
    m_w: int = 8,
) -> tuple[list[list[OneLawTermExact]], OneLawCSR]:
    """Compile any 2-counter Minsky program into a pure positive-cone arity-2 `OneLawCSR` (`CTS_09`)."""
    p_len = len(program)
    theia_check(p_len >= 1 and capacity_d >= 0, "CTS09-DIM", f"Invalid P={p_len}, D={capacity_d}")
    d1 = capacity_d + 1
    n_coords = p_len + 2 * d1

    def pc_idx(q: int) -> int:
        return q

    def c0_idx(v: int) -> int:
        return p_len + v

    def c1_idx(w: int) -> int:
        return p_len + d1 + w

    def next_c0(ins: MinskyInstr, v: int) -> int:
        if ins.op == "inc" and ins.counter == 0:
            return v + 1
        if ins.op == "dec_jz" and ins.counter == 0:
            return v - 1 if v > 0 else 0
        return v

    def next_c1(ins: MinskyInstr, w: int) -> int:
        if ins.op == "inc" and ins.counter == 1:
            return w + 1
        if ins.op == "dec_jz" and ins.counter == 1:
            return w - 1 if w > 0 else 0
        return w

    incoming: list[list[OneLawTermExact]] = [[] for _ in range(n_coords)]

    # 1. PC target coordinates (`0 .. P-1`)
    for q_tgt in range(p_len):
        terms_pc: list[OneLawTermExact] = []
        for q, ins in enumerate(program):
            if ins.op == "halt":
                if q == q_tgt:
                    for v in range(d1):
                        terms_pc.append(OneLawTermExact(1, int(m_w), (pc_idx(q), c0_idx(v))))
            elif ins.op == "inc":
                if ins.q_next == q_tgt:
                    for v in range(d1):
                        terms_pc.append(OneLawTermExact(1, int(m_w), (pc_idx(q), c0_idx(v))))
            elif ins.op == "dec_jz" and ins.counter == 0:
                for v in range(d1):
                    dest = ins.q_next if v > 0 else ins.q_zero
                    if dest == q_tgt:
                        terms_pc.append(OneLawTermExact(1, int(m_w), (pc_idx(q), c0_idx(v))))
            elif ins.op == "dec_jz" and ins.counter == 1:
                for w in range(d1):
                    dest = ins.q_next if w > 0 else ins.q_zero
                    if dest == q_tgt:
                        terms_pc.append(OneLawTermExact(1, int(m_w), (pc_idx(q), c1_idx(w))))
            else:
                theia_check(False, "CTS09-BAD-INSTR", f"Invalid Minsky instruction {ins}")
        incoming[pc_idx(q_tgt)] = terms_pc

    # 2. Counter-0 target coordinates (`P .. P + D`)
    for v_tgt in range(d1):
        terms_c0: list[OneLawTermExact] = []
        for q, ins in enumerate(program):
            for v in range(d1):
                if next_c0(ins, v) == v_tgt:
                    terms_c0.append(OneLawTermExact(1, int(m_w), (pc_idx(q), c0_idx(v))))
        incoming[c0_idx(v_tgt)] = terms_c0

    # 3. Counter-1 target coordinates (`P + D + 1 .. P + 2D + 1`)
    for w_tgt in range(d1):
        terms_c1: list[OneLawTermExact] = []
        for q, ins in enumerate(program):
            for w in range(d1):
                if next_c1(ins, w) == w_tgt:
                    terms_c1.append(OneLawTermExact(1, int(m_w), (pc_idx(q), c1_idx(w))))
        incoming[c1_idx(w_tgt)] = terms_c1

    for row in incoming:
        for e in row:
            theia_check(e.sign == 1 and len(e.factors) == 2, "CTS09-ARITY2", "Expected positive-cone arity-2 edge")

    csr = build_csr_from_incoming(n_coords, incoming, name=f"minsky_P{p_len}_D{capacity_d}")
    return incoming, csr


def encode_minsky_exact(
    p_len: int,
    capacity_d: int,
    z_fp: Fraction,
    cfg: tuple[int, int, int],
) -> list[Fraction]:
    """One-hot physical state encoding (`minskyEncode`) in exact `Fraction` arithmetic."""
    pc, c0, c1 = int(cfg[0]), int(cfg[1]), int(cfg[2])
    theia_check(0 <= pc < p_len and 0 <= c0 <= capacity_d and 0 <= c1 <= capacity_d, "CTS09-ENCODE-BOUNDS", f"Out of capacity D={capacity_d}: {cfg}")
    d1 = capacity_d + 1
    z = [Fraction(0, 1)] * (p_len + 2 * d1)
    z[pc] = Fraction(z_fp)
    z[p_len + c0] = Fraction(z_fp)
    z[p_len + d1 + c1] = Fraction(z_fp)
    return z


def decode_minsky_state(
    p_len: int,
    capacity_d: int,
    z_state: Sequence[Any],
) -> tuple[int, int, int] | None:
    """Physical readout decoder (`minskyDecode`) returning `(pc, c0, c1)` or `None` on overflow/invalid state."""
    d1 = capacity_d + 1
    pcs = [q for q in range(p_len) if z_state[q] > 0]
    c0s = [v for v in range(d1) if z_state[p_len + v] > 0]
    c1s = [w for w in range(d1) if z_state[p_len + d1 + w] > 0]
    if len(pcs) != 1 or len(c0s) != 1 or len(c1s) != 1:
        return None
    return (pcs[0], c0s[0], c1s[0])


# ---------------------------------------------------------------------------
# §10. CTS_10 — Native `m <= 8` Distinct-Tuple Two-Copy BFT Under True State Overrides
# ---------------------------------------------------------------------------


def build_two_copy_distinct_tuple_bft_quorum(
    n_logical: int,
    f_byz: int,
    m_unit: int = 2,
) -> tuple[list[list[OneLawTermExact]], OneLawCSR | None]:
    """Build `bftTwoCopyDistinctTupleHypergraph N (2f + 1) m_unit` (`m_unit <= 8`, `0` duplicate tuples, `CTS_10b`)."""
    q_size = 2 * int(f_byz) + 1
    theia_check(n_logical >= q_size >= 1, "CTS10-N", f"Need N={n_logical} >= 2f+1={q_size}")
    theia_check(1 <= int(m_unit) <= 8, "CTS10-MULT-BUDGET", f"Native tuple mult must be in 1..8, got {m_unit}")
    n_phys = 2 * int(n_logical)

    def copy_idx(b: int, u: int) -> int:
        return (n_logical + u) if b else u

    terms: list[OneLawTermExact] = []
    seen_canonical_tuples: set[tuple[int, ...]] = set()
    for logical_quorum in itertools.combinations(range(n_logical), q_size):
        for bits in itertools.product((0, 1), repeat=q_size):
            facs = tuple(copy_idx(bits[k], logical_quorum[k]) for k in range(q_size))
            canon = tuple(sorted(facs))
            theia_check(
                canon not in seen_canonical_tuples,
                "CTS10-DUPLICATE-TUPLE",
                f"Duplicate canonical factor tuple {canon}",
            )
            seen_canonical_tuples.add(canon)
            terms.append(OneLawTermExact(1, int(m_unit), facs))

    incoming = [list(terms) for _ in range(n_phys)]
    csr = (
        build_csr_from_incoming(n_phys, incoming, name=f"bft_twocopy_N{n_logical}_q{q_size}_m{m_unit}")
        if q_size <= 3
        else None
    )
    return incoming, csr


def simulate_true_byzantine_async_override_exact(
    honest_logical: set[int],
    n_logical: int,
    incoming: Sequence[Sequence[OneLawTermExact]],
    z0: Sequence[Fraction],
    schedule_active: Sequence[Sequence[bool]],
    schedule_rates: Sequence[Sequence[Fraction]],
    byz_state_overrides: Sequence[Sequence[Fraction]],
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> list[list[Fraction]]:
    """Simulate `ol1ByzAsyncIter` where non-honest coordinates jump to arbitrary `[0, 1)` states (`CTS_10b`)."""
    n_phys = 2 * int(n_logical)
    theia_check(len(incoming) == n_phys and len(z0) == n_phys, "CTS10-DIM", "Dimension mismatch")
    ticks = len(schedule_active)
    theia_check(1 <= ticks <= 12, "CTS10-TICKS", f"ticks must be in 1..12, got {ticks}")
    cur = [Fraction(v) for v in z0]
    out = [list(cur)]
    zeros_u = [Fraction(0, 1)] * n_phys
    for t in range(ticks):
        step_hon = recon_step_exact(incoming, cur, zeros_u, g=g, g_l=g_l, tau=tau)["z_recon"]
        nxt: list[Fraction] = []
        for i in range(n_phys):
            owner = i if i < n_logical else (i - n_logical)
            if owner in honest_logical:
                if schedule_active[t][i]:
                    ri = Fraction(schedule_rates[t][i])
                    theia_check(Fraction(0, 1) < ri <= Fraction(1, 1), "CTS10-RATE", f"Bad rate {ri}")
                    nxt.append((Fraction(1, 1) - ri) * cur[i] + ri * step_hon[i])
                else:
                    nxt.append(cur[i])
            else:
                bv = Fraction(byz_state_overrides[t][i])
                theia_check(Fraction(0, 1) <= bv < Fraction(1, 1), "CTS10-BYZ-BOX", f"Bad byz override {bv}")
                nxt.append(bv)
        cur = nxt
        out.append(list(cur))
    return out


# ---------------------------------------------------------------------------
# §11. CTS_11 — Shared-Wiring Non-Quotient vs. Complete Tensor Fiber-Mean Quotient
# ---------------------------------------------------------------------------


def build_leader_shared_fiber_latch(
    n_fiber: int,
    m_s: int = 8,
) -> tuple[list[list[OneLawTermExact]], OneLawCSR]:
    """Build `leaderSharedFiberLatch N m_s` (`G.incoming i = [(+1, m_s, (0, 0))]` for all `i`, `CTS_11a`)."""
    theia_check(n_fiber >= 2 and 1 <= m_s <= 8, "CTS11A-DIM", f"Invalid N={n_fiber}, m_s={m_s}")
    inc = [[OneLawTermExact(1, int(m_s), (0, 0))] for _ in range(n_fiber)]
    return inc, build_csr_from_incoming(n_fiber, inc, name=f"leader_shared_latch_N{n_fiber}")


def build_complete_tensor_fiber_lift(
    m_fiber: int,
    incoming_0: Sequence[Sequence[OneLawTermExact]],
) -> dict[str, Any]:
    """Build `tensorLiftHypergraph K M G0` and `scaleMacroByArity K M G0` (`CTS_11c`)."""
    k_mac = len(incoming_0)
    theia_check(k_mac >= 1 and m_fiber >= 1, "CTS11C-DIM", f"Invalid K={k_mac}, M={m_fiber}")
    n_micro = k_mac * m_fiber

    def embed(k: int, m: int) -> int:
        return k * m_fiber + m

    pi = [i // m_fiber for i in range(n_micro)]
    inc_lift: list[list[OneLawTermExact]] = []
    for i in range(n_micro):
        k = pi[i]
        row_terms: list[OneLawTermExact] = []
        for e in incoming_0[k]:
            theia_check(e.sign in (0, 1), "CTS11C-POS-CONE", "Expected positive-cone sign in {0, +1}")
            arity = len(e.factors)
            for slots in itertools.product(range(m_fiber), repeat=arity):
                facs = tuple(embed(e.factors[pos], slots[pos]) for pos in range(arity))
                row_terms.append(OneLawTermExact(e.sign, e.mult, facs))
        inc_lift.append(row_terms)

    inc_macro_scaled: list[list[OneLawTermExact]] = []
    for k in range(k_mac):
        inc_macro_scaled.append(
            [OneLawTermExact(e.sign, (m_fiber ** len(e.factors)) * e.mult, e.factors) for e in incoming_0[k]]
        )

    return {
        "k_macro": k_mac,
        "m_fiber": m_fiber,
        "n_micro": n_micro,
        "pi": tuple(pi),
        "incoming_lift": inc_lift,
        "incoming_macro_scaled": inc_macro_scaled,
        "csr_lift": build_csr_from_incoming(n_micro, inc_lift, name=f"tensor_lift_K{k_mac}_M{m_fiber}"),
        "csr_macro_scaled": build_csr_from_incoming(k_mac, inc_macro_scaled, name=f"macro_scaled_K{k_mac}_M{m_fiber}"),
    }


def verify_complete_tensor_behavioral_quotient_exact(
    m_fiber: int,
    incoming_0: Sequence[Sequence[OneLawTermExact]],
    r0: Sequence[Fraction],
    z_a0_unsynced: Sequence[Fraction],
    ticks: int = 6,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Verify `Phi_avg(ol1LeakyIter_t(G_lift, zA0)) == ol1LeakyIter_t(G0_scaled, Phi_avg(zA0))` (`CTS_11c`)."""
    theia_check(1 <= ticks <= 12, "CTS11C-TICKS", f"ticks must be in 1..12, got {ticks}")
    built = build_complete_tensor_fiber_lift(m_fiber, incoming_0)
    k_mac = built["k_macro"]
    pi = built["pi"]
    theia_check(len(z_a0_unsynced) == built["n_micro"], "CTS11C-Z0-LEN", "Micro state length mismatch")
    for val in z_a0_unsynced:
        theia_check(Fraction(val) >= 0, "CTS11C-NONNEG", "Micro state must be non-negative")

    def phi_avg(z_vec: Sequence[Fraction]) -> list[Fraction]:
        return [
            sum((Fraction(z_vec[k * m_fiber + m]) for m in range(m_fiber)), Fraction(0, 1)) / Fraction(m_fiber, 1)
            for k in range(k_mac)
        ]

    r_lift = [Fraction(r0[pi[i]]) for i in range(built["n_micro"])]
    traj_lift = rollout_leaky_exact(built["incoming_lift"], z_a0_unsynced, r_lift, ticks, g=g, g_l=g_l, tau=tau)
    traj_mac = rollout_leaky_exact(
        built["incoming_macro_scaled"], phi_avg(z_a0_unsynced), r0, ticks, g=g, g_l=g_l, tau=tau
    )

    max_res = Fraction(0, 1)
    for t in range(ticks + 1):
        proj_t = phi_avg(traj_lift[t])
        for k in range(k_mac):
            res = abs(proj_t[k] - traj_mac[t][k])
            if res > max_res:
                max_res = res
    if max_res != 0:
        theia_check(False, "CTS11C-QUOTIENT-RES", f"Non-zero behavioral quotient drift at ticks={ticks}")
    return {"max_quotient_residual": max_res, "built": built}


# ---------------------------------------------------------------------------
# §12. CTS_12 — Un-Restored Cubic `(19/20)^d` Decay vs. `T = 2L - 1` Restored Quorum Tree
# ---------------------------------------------------------------------------


def build_gain_restored_ternary_quorum_tree(
    merge_depth: int,
    *,
    restore_gain: bool = True,
    m_e: int = 8,
) -> dict[str, Any]:
    """Build exact `K = 3^merge_depth`-leaf ternary quorum tree (`T = 2*merge_depth - 1` vs. un-restored `L`, `CTS_12`)."""
    theia_check(merge_depth >= 1 and 1 <= m_e <= 8, "CTS12-PARAMS", f"Bad depth={merge_depth}, m_e={m_e}")
    n_leaves = 3 ** int(merge_depth)
    incoming: list[list[OneLawTermExact]] = [[] for _ in range(n_leaves)]
    level = list(range(n_leaves))
    for stage in range(int(merge_depth)):
        start = len(incoming)
        for j in range(0, len(level), 3):
            incoming.append([OneLawTermExact(1, int(m_e), (level[j], level[j + 1], level[j + 2]))])
        level = list(range(start, len(incoming)))
        if restore_gain and stage + 1 < int(merge_depth):
            amp_start = len(incoming)
            for cid in level:
                incoming.append([OneLawTermExact(1, int(m_e), (cid,))])
            level = list(range(amp_start, len(incoming)))

    theia_check(len(level) == 1, "CTS12-ROOT", "Expected unique root coordinate")
    root_idx = level[0]
    expected_latency = (2 * int(merge_depth) - 1) if restore_gain else int(merge_depth)
    csr = build_csr_from_incoming(
        len(incoming),
        incoming,
        sens_idx=tuple(range(n_leaves)),
        mot_idx=(root_idx,),
        name=f"ternary_quorum_L{merge_depth}_rest{int(restore_gain)}",
    )
    return {
        "merge_depth": int(merge_depth),
        "n_leaves": n_leaves,
        "n_coords": len(incoming),
        "root_idx": root_idx,
        "latency": expected_latency,
        "incoming": incoming,
        "csr": csr,
    }


# ---------------------------------------------------------------------------
# §13. CTS_13 — Fixed-Gain Obstruction vs. Escape & Arity-Compensated Unscaled Macro Quotient
# ---------------------------------------------------------------------------


def build_noncanonical_fixed_gain_escape_graph(
    m_fiber: int = 2,
) -> tuple[list[list[OneLawTermExact]], OneLawCSR | None]:
    """Build `noncanonicalFixedGainEscapeGraph M` (`g = M^2, g_L = 1`, `∀ M >= 2` pole-canceling witness, `CTS_13a`)."""
    theia_check(m_fiber >= 2, "CTS13A-ESCAPE-M", f"Expected m_fiber >= 2, got {m_fiber}")
    m2 = m_fiber - 1
    dyads = [
        OneLawTermExact(1, m2, (a, b))
        for a in range(m_fiber)
        for b in range(m_fiber)
    ]
    inc: list[list[OneLawTermExact]] = [[] for _ in range(m_fiber)]
    inc.append([OneLawTermExact(1, 1, (a,)) for a in range(m_fiber)] + list(dyads))
    for _ in range(m_fiber - 1):
        inc.append([OneLawTermExact(0, 1, (a,)) for a in range(m_fiber)] + list(dyads))

    csr: OneLawCSR | None = None
    if 2 * m2 <= 8:
        dyads_csr: list[OneLawTermExact] = []
        for a in range(m_fiber):
            dyads_csr.append(OneLawTermExact(1, m2, (a, a)))
            for b in range(a + 1, m_fiber):
                dyads_csr.append(OneLawTermExact(1, 2 * m2, (a, b)))
        inc_csr: list[list[OneLawTermExact]] = [[] for _ in range(m_fiber)]
        inc_csr.append([OneLawTermExact(1, 1, (a,)) for a in range(m_fiber)] + list(dyads_csr))
        for _ in range(m_fiber - 1):
            inc_csr.append([OneLawTermExact(0, 1, (a,)) for a in range(m_fiber)] + list(dyads_csr))
        csr = build_csr_from_incoming(
            2 * m_fiber,
            inc_csr,
            sens_idx=tuple(range(m_fiber)),
            mot_idx=tuple(range(m_fiber, 2 * m_fiber)),
            name=f"noncanonical_escape_M{m_fiber}",
        )
    return inc, csr


def build_arity_compensated_tensor_fiber_lift(
    m_fiber: int,
    incoming_0: Sequence[Sequence[OneLawTermExact]],
    d_max: int = 3,
    *,
    enforce_native_budget: bool = False,
) -> dict[str, Any]:
    """Build `compensatedTensorLiftHypergraph K M d_max G0` preserving unscaled `G0` at `g / M^d_max` (`CTS_13b`)."""
    k_mac = len(incoming_0)
    theia_check(k_mac >= 1 and m_fiber >= 1 and d_max >= 1, "CTS13B-DIM", "Invalid dimensions")
    n_micro = k_mac * m_fiber

    def embed(k: int, m: int) -> int:
        return k * m_fiber + m

    native_budget_ok = True
    max_micro_mult = 0
    for row in incoming_0:
        for e in row:
            theia_check(e.sign in (0, 1), "CTS13B-POS-CONE", "Expected sign in {0, +1}")
            arity = len(e.factors)
            theia_check(1 <= arity <= d_max, "CTS13B-ARITY-DMAX", f"Arity {arity} outside 1..{d_max}")
            m_comp = (m_fiber ** (d_max - arity)) * int(e.mult)
            if m_comp > max_micro_mult:
                max_micro_mult = m_comp
            if arity > 3 or m_comp > 8:
                native_budget_ok = False

    if enforce_native_budget and not native_budget_ok:
        theia_check(
            False,
            "CTS13B-NATIVE-BUDGET-EXCEEDED",
            f"Compensated micro-multiplicity {max_micro_mult} exceeds native MAX_TUPLE_MULT=8 (M={m_fiber}, d_max={d_max})",
        )

    pi = [i // m_fiber for i in range(n_micro)]
    inc_comp: list[list[OneLawTermExact]] = []
    for i in range(n_micro):
        k = pi[i]
        row_terms: list[OneLawTermExact] = []
        for e in incoming_0[k]:
            arity = len(e.factors)
            m_comp = (m_fiber ** (d_max - arity)) * int(e.mult)
            for slots in itertools.product(range(m_fiber), repeat=arity):
                facs = tuple(embed(e.factors[pos], slots[pos]) for pos in range(arity))
                row_terms.append(OneLawTermExact(e.sign, m_comp, facs))
        inc_comp.append(row_terms)

    # Coalesce symmetric unordered tuples `(a, b)` + `(b, a)` ONLY when building `OneLawCSR` if within `<= 8`,
    # or build CSR directly when macro factors are distinct macro fibers (where all `M^k` micro-tuples have distinct sorted multisets!).
    csr_comp: OneLawCSR | None = None
    if native_budget_ok:
        coalesced_ok = True
        inc_coalesced: list[list[OneLawTermExact]] = []
        for row in inc_comp:
            acc: dict[tuple[int, tuple[int, ...]], int] = {}
            for e in row:
                key = (int(e.sign), tuple(sorted(e.factors)))
                acc[key] = acc.get(key, 0) + int(e.mult)
                if acc[key] > 8:
                    coalesced_ok = False
            inc_coalesced.append([OneLawTermExact(s, m, f) for (s, f), m in acc.items()])
        if coalesced_ok:
            csr_comp = build_csr_from_incoming(n_micro, inc_coalesced, name=f"comp_tensor_K{k_mac}_M{m_fiber}")

    csr_macro_unscaled = build_csr_from_incoming(k_mac, incoming_0, name=f"macro_unscaled_K{k_mac}")
    return {
        "k_macro": k_mac,
        "m_fiber": m_fiber,
        "d_max": d_max,
        "n_micro": n_micro,
        "pi": tuple(pi),
        "native_budget_ok": native_budget_ok,
        "max_micro_mult": max_micro_mult,
        "incoming_comp": inc_comp,
        "csr_comp": csr_comp,
        "csr_macro_unscaled": csr_macro_unscaled,
    }


def verify_arity_compensated_unscaled_macro_quotient_exact(
    m_fiber: int,
    incoming_0: Sequence[Sequence[OneLawTermExact]],
    r0: Sequence[Fraction],
    z_a0_unsynced: Sequence[Fraction],
    d_max: int = 3,
    ticks: int = 6,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Verify `Phi_avg(F_{G_comp, g/M^d_max}^t(zA0)) == F_{G0, g}^t(Phi_avg(zA0))` on unscaled `G0` (`CTS_13b`)."""
    theia_check(1 <= ticks <= 12, "CTS13B-TICKS", f"ticks must be in 1..12, got {ticks}")
    built = build_arity_compensated_tensor_fiber_lift(m_fiber, incoming_0, d_max=d_max)
    k_mac = built["k_macro"]
    pi = built["pi"]
    theia_check(len(z_a0_unsynced) == built["n_micro"], "CTS13B-Z0-LEN", "Micro state length mismatch")

    def phi_avg(z_vec: Sequence[Fraction]) -> list[Fraction]:
        return [
            sum((Fraction(z_vec[k * m_fiber + m]) for m in range(m_fiber)), Fraction(0, 1)) / Fraction(m_fiber, 1)
            for k in range(k_mac)
        ]

    g_micro = Fraction(g) / (Fraction(m_fiber, 1) ** int(d_max))
    r_lift = [Fraction(r0[pi[i]]) for i in range(built["n_micro"])]
    traj_comp = rollout_leaky_exact(built["incoming_comp"], z_a0_unsynced, r_lift, ticks, g=g_micro, g_l=g_l, tau=tau)
    traj_unscaled = rollout_leaky_exact(incoming_0, phi_avg(z_a0_unsynced), r0, ticks, g=g, g_l=g_l, tau=tau)

    max_res = Fraction(0, 1)
    for t in range(ticks + 1):
        proj_t = phi_avg(traj_comp[t])
        for k in range(k_mac):
            res = abs(proj_t[k] - traj_unscaled[t][k])
            if res > max_res:
                max_res = res
    if max_res != 0:
        theia_check(False, "CTS13B-UNSCALED-RES", f"Non-zero unscaled macro quotient drift {max_res}")
    return {"max_unscaled_residual": max_res, "g_micro": g_micro, "built": built}


# ---------------------------------------------------------------------------
# §14. CTS_14 — Simultaneous Quorum vs. Async Relay Skew & Composed Arbitrary-`f` Native BFT Machine
# ---------------------------------------------------------------------------


def simulate_leaf_driven_quorum_tree_exact(
    merge_depth: int,
    leaf_traj: Sequence[Sequence[Fraction]],
    schedule_active: Sequence[Sequence[bool]] | None = None,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = Fraction(1, 64),
) -> dict[str, Any]:
    """Simulate `ol1LeafDrivenIter` (sync) or `ol1LeafDrivenAsyncIter` (async relay hold) on `grTree 3 8` (`CTS_14a`)."""
    spec = build_gain_restored_ternary_quorum_tree(merge_depth, restore_gain=True, m_e=8)
    n_leaves = spec["n_leaves"]
    n_coords = spec["n_coords"]
    ticks = len(leaf_traj) - 1
    theia_check(1 <= ticks <= 12, "CTS14A-TICKS", f"ticks must be in 1..12, got {ticks}")
    cur = [Fraction(leaf_traj[0][i]) if i < n_leaves else Fraction(0, 1) for i in range(n_coords)]
    traj = [list(cur)]
    zeros_u = [Fraction(0, 1)] * n_coords
    for t in range(ticks):
        step_all = recon_step_exact(spec["incoming"], cur, zeros_u, g=g, g_l=g_l, tau=tau)["z_recon"]
        nxt: list[Fraction] = []
        for i in range(n_coords):
            if i < n_leaves:
                nxt.append(Fraction(leaf_traj[t + 1][i]))
            elif schedule_active is None or schedule_active[t][i]:
                nxt.append(step_all[i])
            else:
                nxt.append(cur[i])
        cur = nxt
        traj.append(list(cur))
    return {"spec": spec, "trajectory": traj, "root_trajectory": [row[spec["root_idx"]] for row in traj]}


def build_composed_native_bft_relay_commit_machine(
    n_logical: int,
    f_byz: int,
    m_e: int = 8,
) -> dict[str, Any]:
    """Build complete physical `bftNativeRelayCommitHypergraph 3 m_e N (2f+1) L` (`1 <= k <= 3`, `m <= 8`, `CTS_14b`)."""
    q_size = 2 * int(f_byz) + 1
    theia_check(n_logical >= q_size >= 1 and 1 <= m_e <= 8, "CTS14B-PARAMS", "Invalid BFT machine parameters")
    merge_depth = 1
    while (3 ** merge_depth) < q_size:
        merge_depth += 1

    base_tree = build_gain_restored_ternary_quorum_tree(merge_depth, restore_gain=True, m_e=m_e)
    s_tree = base_tree["n_coords"]
    n_leaves = base_tree["n_leaves"]
    tree_root_local = base_tree["root_idx"]

    # Compute local pipeline stage `0 .. 2*merge_depth - 1` inside `base_tree`
    local_stages = [0] * s_tree
    for j in range(n_leaves, s_tree):
        parents = base_tree["incoming"][j][0].factors
        local_stages[j] = 1 + max(local_stages[p] for p in parents)

    quorums = list(itertools.combinations(range(n_logical), q_size))
    c_quorums = len(quorums)
    per_node = c_quorums * s_tree + 2
    m_tot = n_logical * per_node

    def tree_coord(u: int, r_idx: int, j: int) -> int:
        return u * per_node + r_idx * s_tree + j

    def prop_coord(u: int) -> int:
        return u * per_node + c_quorums * s_tree

    def commit_coord(u: int) -> int:
        return u * per_node + c_quorums * s_tree + 1

    owner = [idx // per_node for idx in range(m_tot)]
    coord_stage = [0] * m_tot
    incoming: list[list[OneLawTermExact]] = [[] for _ in range(m_tot)]

    for u in range(n_logical):
        p_idx = prop_coord(u)
        incoming[p_idx] = [OneLawTermExact(1, int(m_e), (p_idx, p_idx))]
        coord_stage[p_idx] = 0

        root_terms: list[OneLawTermExact] = []
        for r_idx, fs in enumerate(quorums):
            for j in range(s_tree):
                g_idx = tree_coord(u, r_idx, j)
                coord_stage[g_idx] = local_stages[j]
                if j < n_leaves:
                    src_logical = fs[j % q_size]
                    incoming[g_idx] = [OneLawTermExact(1, int(m_e), (prop_coord(src_logical),))]
                else:
                    incoming[g_idx] = [
                        OneLawTermExact(
                            e.sign,
                            e.mult,
                            tuple(tree_coord(u, r_idx, loc_f) for loc_f in e.factors),
                        )
                        for e in base_tree["incoming"][j]
                    ]
            root_terms.append(OneLawTermExact(1, int(m_e), (tree_coord(u, r_idx, tree_root_local),)))

        c_idx = commit_coord(u)
        incoming[c_idx] = root_terms
        coord_stage[c_idx] = 2 * merge_depth

    # Verify global native resource compliance (`Nodup`, `.pos`, `m <= 8`, `1 <= k <= 3`) across EVERY coordinate
    for idx, row in enumerate(incoming):
        seen: set[tuple[int, ...]] = set()
        for e in row:
            canon = tuple(sorted(e.factors))
            theia_check(canon not in seen, "CTS14B-NODUP", f"Duplicate factor tuple at coord {idx}")
            seen.add(canon)
            theia_check(
                e.sign == 1 and 1 <= e.mult <= 8 and 1 <= len(e.factors) <= 3,
                "CTS14B-NATIVE-LEGAL",
                f"Illegal term at coord {idx}: sign={e.sign}, mult={e.mult}, arity={len(e.factors)}",
            )

    csr = build_csr_from_incoming(
        m_tot,
        incoming,
        sens_idx=tuple(prop_coord(u) for u in range(n_logical)),
        mot_idx=tuple(commit_coord(u) for u in range(n_logical)),
        name=f"bft_composed_N{n_logical}_f{f_byz}_q{q_size}",
    )
    return {
        "n_logical": n_logical,
        "f_byz": f_byz,
        "q_size": q_size,
        "merge_depth": merge_depth,
        "c_quorums": c_quorums,
        "per_node": per_node,
        "m_tot": m_tot,
        "max_stage": 2 * merge_depth,
        "owner": tuple(owner),
        "coord_stage": tuple(coord_stage),
        "prop_coords": tuple(prop_coord(u) for u in range(n_logical)),
        "commit_coords": tuple(commit_coord(u) for u in range(n_logical)),
        "incoming": incoming,
        "csr": csr,
    }


def simulate_owned_byzantine_async_exact(
    machine: dict[str, Any],
    honest_logical: set[int],
    z0: Sequence[Fraction],
    schedule_active: Sequence[Sequence[bool]],
    schedule_rates: Sequence[Sequence[Fraction]],
    byz_state_overrides: Sequence[Sequence[Fraction]],
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = Fraction(1, 64),
) -> list[list[Fraction]]:
    """Simulate `ol1OwnedByzAsyncIter` on the composed physical BFT machine (`CTS_14b`)."""
    m_tot = machine["m_tot"]
    owner = machine["owner"]
    inc = machine["incoming"]
    ticks = len(schedule_active)
    theia_check(1 <= ticks <= 12, "CTS14B-TICKS", f"ticks must be in 1..12, got {ticks}")
    cur = [Fraction(v) for v in z0]
    out = [list(cur)]
    zeros_u = [Fraction(0, 1)] * m_tot
    for t in range(ticks):
        step_hon = recon_step_exact(inc, cur, zeros_u, g=g, g_l=g_l, tau=tau)["z_recon"]
        nxt: list[Fraction] = []
        for i in range(m_tot):
            if owner[i] in honest_logical:
                if schedule_active[t][i]:
                    ri = Fraction(schedule_rates[t][i])
                    theia_check(Fraction(0, 1) < ri <= Fraction(1, 1), "CTS14B-RATE", f"Bad rate {ri}")
                    nxt.append((Fraction(1, 1) - ri) * cur[i] + ri * step_hon[i])
                else:
                    nxt.append(cur[i])
            else:
                bv = Fraction(byz_state_overrides[t][i])
                theia_check(Fraction(0, 1) <= bv < Fraction(1, 1), "CTS14B-BYZ-BOX", f"Bad override {bv}")
                nxt.append(bv)
        cur = nxt
        out.append(list(cur))
    return out
