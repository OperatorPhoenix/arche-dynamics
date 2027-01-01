"""arche_dynamics.readout -- Exact-Rational & IEEE-754 float32 Saturating Hypergraph Readout, 3-Channel Force Split & Phase Boundary Helpers.

Theorem anchors (`AtlasTheory.Reflux` & `OneLawCausalEmergenceAndReadout`):
  - `recon_step_f32`: bit-exact IEEE-754 `float32` CSR row-slot step (`0.0`-ULP vs. Direct-PTX engines),
  - Exhaustive 3-Channel Divisive Force Calculus `(N_i^+, N_i^-, D_i^0)` (`S_i = N_i^+ - N_i^-`,
    `D_i = N_i^+ + N_i^- + D_i^0`) and `audit_three_channel_unmasking`,
  - Exact per-hyperedge Exact Force-Balance Accounting (`0` rational residual),
  - `recon_step_exact`: arbitrary-precision `fractions.Fraction` evaluator (`0` rational residual).
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import Any, Sequence

import numpy as np

from .schema import (
    F32,
    GL_EXACT,
    GL_F32,
    G_EXACT,
    G_F32,
    NonMutationGuard,
    TheiaCircuit,
    CircuitTerm,
    TAU_EXACT,
    TAU_F32,
    admit_f32_vector,
    coerce_circuit,
    format_exact_fraction,
    theia_check,
)


def dual_fraction_f32_dict(val: Fraction) -> dict[str, Any]:
    """Canonical dual exact-`Fraction` + IEEE-754 `float32` diagnostic pair."""
    return {
        "exact": format_exact_fraction(val),
        "f32": float(F32(float(val))),
    }


def bitwise_ulp_stats(a: np.ndarray, b: np.ndarray) -> tuple[int, int]:
    """Return `(n_mismatch, max_ulp)` via exact `uint32` IEEE-754 sign-magnitude bit comparison."""
    ua = np.ascontiguousarray(a, dtype=np.float32).view(np.uint32)
    ub = np.ascontiguousarray(b, dtype=np.float32).view(np.uint32)
    theia_check(ua.shape == ub.shape, "ULP-SHAPE", f"Shape mismatch {ua.shape} vs {ub.shape}")
    diff = ua != ub
    n_bad = int(np.count_nonzero(diff))
    if n_bad == 0:
        return 0, 0
    ia = np.where(
        (ua & np.uint32(0x80000000)) != 0,
        np.int64(0x80000000) - ua.astype(np.int64),
        ua.astype(np.int64),
    )
    ib = np.where(
        (ub & np.uint32(0x80000000)) != 0,
        np.int64(0x80000000) - ub.astype(np.int64),
        ub.astype(np.int64),
    )
    return n_bad, int(np.max(np.abs(ia[diff] - ib[diff])))


def shrink_tau_exact(tau: Fraction, y: Fraction) -> Fraction:
    """Exact soft quiet-floor shrinkage `shrink_tau(y)` (`Arche.Core.shrinkTau`)."""
    if y > tau:
        return y - tau
    if y < -tau:
        return y + tau
    return Fraction(0, 1)


noise_deadzone_exact = shrink_tau_exact


def fixed_point_z_star(tau: Fraction | float) -> Fraction | float:
    """Exact saddle-node tangency state `z*(tau) = (1 - 4*tau + sqrt(1 + 8*tau)) / 4` (`CTS_01a`).

    Returns an exact `Fraction` when `tau` is a `Fraction` and `1 + 8*tau` is a rational square,
    and otherwise returns a finite `float`.
    """
    if isinstance(tau, (bool, np.bool_)):
        theia_check(False, "ZSTAR-TAU", f"tau cannot be bool: {tau!r}")
    if isinstance(tau, Fraction):
        theia_check(Fraction(0, 1) <= tau < Fraction(1, 1), "ZSTAR-TAU", f"tau out of [0, 1): {tau}")
        disc = Fraction(1, 1) + Fraction(8, 1) * tau
        rn = math.isqrt(disc.numerator)
        rd = math.isqrt(disc.denominator)
        if rn * rn == disc.numerator and rd * rd == disc.denominator:
            return (Fraction(1, 1) - Fraction(4, 1) * tau + Fraction(rn, rd)) / Fraction(4, 1)
        tau_f = float(tau)
    else:
        tau_f = float(tau)
        theia_check(0.0 <= tau_f < 1.0, "ZSTAR-TAU", f"tau out of [0, 1): {tau_f}")
    return (1.0 - 4.0 * tau_f + math.sqrt(1.0 + 8.0 * tau_f)) / 4.0


def critical_load_c_star(
    m_s: Fraction | float | int,
    tau: Fraction | float,
) -> Fraction | float:
    """Exact multi-rate saddle-node critical load `c*(m_s, tau) = m_s * z*^2 * (1 - tau - z*) / (z* + tau)` (`CTS_01a`).

    Reduces to `m_s / 4` at `tau = 0` (`6/11` external shunt rim at `m_s = 8, g = 11/32, g_L = 1/2`),
    and shifts strictly downward (`c*(m_s, tau) < m_s / 4`) for every `tau > 0`.
    """
    if isinstance(m_s, (int, Fraction)) and not isinstance(m_s, bool) and isinstance(tau, Fraction):
        ms_q = Fraction(m_s)
        theia_check(ms_q > 0, "CSTAR-MS", f"m_s must be > 0, got {ms_q}")
        z_s = fixed_point_z_star(tau)
        if isinstance(z_s, Fraction):
            return ms_q * (z_s * z_s * (Fraction(1, 1) - tau - z_s)) / (z_s + tau)
    ms_f = float(m_s)
    tau_f = float(tau)
    theia_check(ms_f > 0.0, "CSTAR-MS", f"m_s must be > 0, got {ms_f}")
    z_f = float(fixed_point_z_star(tau_f))
    return ms_f * (z_f * z_f) * (1.0 - tau_f - z_f) / (z_f + tau_f)


def recon_step_exact(
    incoming: Sequence[Sequence[CircuitTerm]],
    z_prev: Sequence[Fraction],
    u_full: Sequence[Fraction] | None = None,
    *,
    muted_edges_by_coord: dict[int, set[int]] | None = None,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Exact-rational `fractions.Fraction` Cost-and-Strain step, 3-channel force split, and exact force-balance accounting."""
    n = len(incoming)
    theia_check(len(z_prev) == n, "EXACT-Z-LEN", f"len(z_prev)={len(z_prev)} != {n}")
    u_vec = [Fraction(0, 1)] * n if u_full is None else [Fraction(x) for x in u_full]
    theia_check(len(u_vec) == n, "EXACT-U-LEN", f"len(u_full)={len(u_vec)} != {n}")

    z_next: list[Fraction] = []
    y_target: list[Fraction] = []
    pos_flux: list[Fraction] = []
    neg_flux: list[Fraction] = []
    shunt_flux: list[Fraction] = []
    s_list: list[Fraction] = []
    d_list: list[Fraction] = []
    fan_residuals: list[Fraction] = []

    for i in range(n):
        muted = set() if muted_edges_by_coord is None else muted_edges_by_coord.get(i, set())
        n_pos = Fraction(0, 1)
        n_neg = Fraction(0, 1)
        d_zero = Fraction(0, 1)
        s_acc = Fraction(0, 1)
        d_acc = Fraction(0, 1)
        term_records: list[tuple[Fraction, Fraction]] = []
        for idx_e, term in enumerate(incoming[i]):
            p = Fraction(0, 1) if idx_e in muted else term.eval_prod(z_prev)
            signed_mp = Fraction(term.sign * term.mult, 1) * p
            abs_mp = Fraction(term.mult, 1) * abs(p)
            s_acc += signed_mp
            d_acc += abs_mp
            if term.sign == 0:
                d_zero += abs_mp
            elif signed_mp > 0:
                n_pos += signed_mp
            elif signed_mp < 0:
                n_neg += -signed_mp
            term_records.append((signed_mp, abs_mp))

        theia_check(s_acc == n_pos - n_neg, "EXACT-3CH-S", f"S != N+ - N- at coord {i}")
        theia_check(d_acc == n_pos + n_neg + d_zero, "EXACT-3CH-D", f"D != N+ + N- + D0 at coord {i}")

        den = g_l + abs(u_vec[i]) + g * d_acc
        y_i = (u_vec[i] + g * s_acc) / den
        z_i = noise_deadzone_exact(tau, y_i)

        boundary_fan = u_vec[i] - y_i * (g_l + abs(u_vec[i]))
        edge_fan_sum = sum((g * (ds_e - y_i * dd_e) for ds_e, dd_e in term_records), Fraction(0, 1))
        fan_res = boundary_fan + edge_fan_sum
        theia_check(fan_res == 0, "EXACT-FORCE-BALANCE", f"Nonzero exact fan residual {fan_res} at coord {i}")

        y_target.append(y_i)
        z_next.append(z_i)
        pos_flux.append(n_pos)
        neg_flux.append(n_neg)
        shunt_flux.append(d_zero)
        s_list.append(s_acc)
        d_list.append(d_acc)
        fan_residuals.append(fan_res)

    return {
        "y_target": y_target,
        "z_recon": z_next,
        "S": s_list,
        "D": d_list,
        "pos_flux": pos_flux,
        "neg_flux": neg_flux,
        "pure_shunt_flux": shunt_flux,
        "max_abs_balance_residual": max((abs(r) for r in fan_residuals), default=Fraction(0, 1)),
    }


def recon_step_f32(
    csr_like: Any,
    z_prev: np.ndarray,
    u_sens: np.ndarray | Sequence[float] | None = None,
    *,
    z_observed: np.ndarray | None = None,
    muted_edges: np.ndarray | Sequence[int] | None = None,
    g: np.float32 = G_F32,
    g_l: np.float32 = GL_F32,
    tau: np.float32 = TAU_F32,
    tug_of_war_ratio_thr: float = 3.0,
) -> dict[str, Any]:
    """Exact `0.0`-ULP IEEE-754 `float32` Cost-and-Strain readout, 3-channel force split & exact force-balance accounting."""
    csr: TheiaCircuit = coerce_circuit(csr_like)
    u_arr = None if u_sens is None else np.asarray(u_sens)
    with NonMutationGuard(z_prev, u_arr if isinstance(u_sens, np.ndarray) else None, z_observed) as guard:
        n = csr.n_coords
        roff, eds = csr.row_off, csr.edges
        zo = admit_f32_vector(z_prev, n, "Z-SHAPE", "z_prev")
        n_edges = int(eds.shape[0])

        u = np.zeros(n, dtype=np.float32)
        if u_sens is not None and csr.sens_idx.size > 0:
            us = admit_f32_vector(u_sens, int(csr.sens_idx.size), "INPUT-SHAPE", "u_sens")
            u[csr.sens_idx] = us

        deg = roff[1:] - roff[:-1]
        edge_tgt = np.repeat(np.arange(n, dtype=np.int32), deg)

        if n_edges > 0:
            j0, j1, j2, meta = eds["j0"], eds["j1"], eds["j2"], eds["meta"]
            p = zo[j0].astype(np.float32, copy=True)
            m1, m2 = j1 >= 0, j2 >= 0
            if np.any(m1):
                p[m1] = np.multiply(p[m1], zo[j1[m1]], dtype=np.float32)
            if np.any(m2):
                p[m2] = np.multiply(p[m2], zo[j2[m2]], dtype=np.float32)
            if muted_edges is not None:
                me_arr = (
                    muted_edges
                    if (isinstance(muted_edges, np.ndarray) and muted_edges.dtype == np.bool_)
                    else np.asarray(list(muted_edges), dtype=np.intp)
                )
                if me_arr.size > 0:
                    p[me_arr] = F32(0.0)
            sign_s = (meta & 0xF).astype(np.int32) - 1
            mult = (meta >> 4).astype(np.float32)
            mp = np.multiply(mult, p, dtype=np.float32)
            am = np.multiply(mult, np.abs(p), dtype=np.float32)
            edge_num_flux = np.where(sign_s > 0, mp, np.where(sign_s < 0, -mp, F32(0.0))).astype(np.float32)
            edge_den_contrib = np.multiply(g, am, dtype=np.float32)
        else:
            p = mp = am = edge_num_flux = edge_den_contrib = np.zeros(0, dtype=np.float32)
            sign_s = np.zeros(0, dtype=np.int32)

        s_acc = np.zeros(n, dtype=np.float32)
        d_acc = np.zeros(n, dtype=np.float32)
        pos_flux = np.zeros(n, dtype=np.float32)
        neg_flux = np.zeros(n, dtype=np.float32)
        pure_shunt_flux = np.zeros(n, dtype=np.float32)

        max_deg = int(deg.max()) if n > 0 else 0
        for d in range(max_deg):
            rows = np.flatnonzero(deg > d)
            eidx = roff[rows] + d
            nz = p[eidx] != F32(0.0)
            if not np.any(nz):
                continue
            r_nz, e_nz = rows[nz], eidx[nz]
            sg = sign_s[e_nz]
            pos = sg > 0
            neg = sg < 0
            sh = sg == 0
            if np.any(pos):
                s_acc[r_nz[pos]] = np.add(s_acc[r_nz[pos]], mp[e_nz[pos]], dtype=np.float32)
            if np.any(neg):
                s_acc[r_nz[neg]] = np.subtract(s_acc[r_nz[neg]], mp[e_nz[neg]], dtype=np.float32)
            if np.any(sh):
                pure_shunt_flux[r_nz[sh]] = np.add(pure_shunt_flux[r_nz[sh]], am[e_nz[sh]], dtype=np.float32)
            fl_nz = edge_num_flux[e_nz]
            f_pos = fl_nz > F32(0.0)
            f_neg = fl_nz < F32(0.0)
            if np.any(f_pos):
                pos_flux[r_nz[f_pos]] = np.add(pos_flux[r_nz[f_pos]], fl_nz[f_pos], dtype=np.float32)
            if np.any(f_neg):
                neg_flux[r_nz[f_neg]] = np.add(neg_flux[r_nz[f_neg]], -fl_nz[f_neg], dtype=np.float32)
            d_acc[r_nz] = np.add(d_acc[r_nz], am[e_nz], dtype=np.float32)

        num = np.add(u, np.multiply(g, s_acc, dtype=np.float32), dtype=np.float32)
        den = np.add(
            np.add(g_l, np.abs(u), dtype=np.float32),
            np.multiply(g, d_acc, dtype=np.float32),
            dtype=np.float32,
        )
        active_eq = (u != F32(0.0)) | (d_acc != F32(0.0))
        y_target = np.zeros(n, dtype=np.float32)
        y_target[active_eq] = np.divide(num[active_eq], den[active_eq], dtype=np.float32)
        z_recon = np.where(
            y_target > tau,
            np.subtract(y_target, tau, dtype=np.float32),
            np.where(y_target < F32(-tau), np.add(y_target, tau, dtype=np.float32), F32(0.0)),
        ).astype(np.float32)

        u64 = u.astype(np.float64)
        g64, gl64 = float(g), float(g_l)
        if n_edges > 0:
            fl64 = edge_num_flux.astype(np.float64)
            am64 = am.astype(np.float64)
            s64 = np.bincount(edge_tgt, weights=fl64, minlength=n)
            d64 = np.bincount(edge_tgt, weights=am64, minlength=n)
            y64 = (u64 + g64 * s64) / (gl64 + np.abs(u64) + g64 * d64)
            y_at_tgt = y64[edge_tgt]
            edge_divisive_fan = g64 * (fl64 - y_at_tgt * am64)
            edge_fan_sum = np.bincount(edge_tgt, weights=edge_divisive_fan, minlength=n)
            edge_shunt_share = np.divide(edge_den_contrib, den[edge_tgt], dtype=np.float32)
        else:
            y64 = u64 / (gl64 + np.abs(u64))
            edge_divisive_fan = np.zeros(0, dtype=np.float64)
            edge_fan_sum = np.zeros(n, dtype=np.float64)
            edge_shunt_share = np.zeros(0, dtype=np.float32)

        boundary_fan = u64 - y64 * (gl64 + np.abs(u64))
        force_balance_res = boundary_fan + edge_fan_sum

        num_pulse_load = (pos_flux + neg_flux).astype(np.float64)
        num_net_wave = np.abs(pos_flux.astype(np.float64) - neg_flux.astype(np.float64))
        kappa_subtractive = np.where(
            num_pulse_load <= 1e-12,
            1.0,
            num_pulse_load / np.maximum(num_net_wave, 1e-12),
        )
        pure_shunt_share = np.divide(np.multiply(g, pure_shunt_flux, dtype=np.float32), den, dtype=np.float32)

        tug_of_war_nodes = (
            np.flatnonzero((pos_flux > F32(1e-4)) & (neg_flux > F32(1e-4)) & (kappa_subtractive >= float(tug_of_war_ratio_thr)))
            .astype(int)
            .tolist()
        )
        pure_shunt_gated_nodes = (
            np.flatnonzero((pure_shunt_flux > F32(1e-4)) & (num_pulse_load <= 1e-6) & (u == F32(0.0)))
            .astype(int)
            .tolist()
        )
        dark_rest_nodes = np.flatnonzero((d_acc == F32(0.0)) & (u == F32(0.0))).astype(int).tolist()

        out: dict[str, Any] = {
            "z_recon": z_recon,
            "y_target": y_target,
            "S": s_acc,
            "D": d_acc,
            "den": den,
            "u_full": u,
            "pos_flux": pos_flux,
            "neg_flux": neg_flux,
            "pure_shunt_flux": pure_shunt_flux,
            "kappa_subtractive": kappa_subtractive,
            "edge_target": edge_tgt,
            "edge_p": p,
            "edge_am": am,
            "edge_sign": sign_s,
            "edge_num_flux": edge_num_flux,
            "edge_den_contrib": edge_den_contrib,
            "edge_shunt_share": edge_shunt_share,
            "edge_divisive_fan": edge_divisive_fan,
            "boundary_fan": boundary_fan,
            "pure_shunt_share": pure_shunt_share,
            "max_force_balance_residual": float(np.max(np.abs(force_balance_res))) if n > 0 else 0.0,
            "max_three_channel_s_err": float(np.max(np.abs(s_acc - (pos_flux - neg_flux)))) if n > 0 else 0.0,
            "max_three_channel_d_err": float(
                np.max(np.abs(d_acc - (pos_flux + neg_flux + pure_shunt_flux)))
            ) if n > 0 else 0.0,
            "regimes": {
                "n_dark_rest": len(dark_rest_nodes),
                "n_pure_shunt_gated": len(pure_shunt_gated_nodes),
                "n_subtractive_tug_of_war": len(tug_of_war_nodes),
                "subtractive_tug_of_war_coords": tug_of_war_nodes,
                "pure_shunt_gated_coords": pure_shunt_gated_nodes,
            },
        }
        if z_observed is not None:
            n_bad, max_ulp = bitwise_ulp_stats(z_recon, z_observed)
            out["n_ulp_mismatch"] = n_bad
            out["max_ulp_diff"] = max_ulp
        out["non_mutation"] = guard.verify()
        return out


def audit_three_channel_unmasking(
    pos_flux_i: float,
    neg_flux_i: float,
    pure_shunt_i: float,
    *,
    eps_pos: float = 0.0,
    eps_neg: float = 0.10,
    eps_shunt: float = 0.10,
    u_i: float = 0.0,
    g: float = float(G_EXACT),
    g_l: float = float(GL_EXACT),
    tau: float = float(TAU_EXACT),
) -> dict[str, Any]:
    """Quantify 3-channel divisive unmasking (`msl4` / `theia_subtractiveScar_unmasking_vs_pureShunt_jitterImmunity`)."""
    np_f = max(0.0, float(pos_flux_i))
    nn_f = max(0.0, float(neg_flux_i))
    d0_f = max(0.0, float(pure_shunt_i))
    theia_check(eps_pos < 1.0 and eps_neg < 1.0 and eps_shunt < 1.0, "EPS-RANGE", "Perturbations must be < 1")

    s_clean = np_f - nn_f
    d_clean = np_f + nn_f + d0_f
    den_clean = g_l + abs(u_i) + g * d_clean
    y_clean = (u_i + g * s_clean) / den_clean

    np_p = (1.0 - eps_pos) * np_f
    nn_p = (1.0 - eps_neg) * nn_f
    d0_p = (1.0 - eps_shunt) * d0_f
    s_pert = np_p - nn_p
    d_pert = np_p + nn_p + d0_p
    den_pert = g_l + abs(u_i) + g * d_pert
    y_pert = (u_i + g * s_pert) / den_pert

    def _shrink(v: float) -> float:
        return (v - tau) if v > tau else ((v + tau) if v < -tau else 0.0)

    z_clean = _shrink(y_clean)
    z_pert = _shrink(y_pert)
    pulse_load = np_f + nn_f
    kappa = 1.0 if pulse_load <= 1e-15 else pulse_load / max(abs(s_clean), 1e-15)
    return {
        "N_pos": np_f,
        "N_neg": nn_f,
        "D_pure_shunt": d0_f,
        "den_clean": den_clean,
        "y_clean": y_clean,
        "y_pert": y_pert,
        "z_clean": z_clean,
        "z_pert": z_pert,
        "unmasked_y_drift": y_pert - y_clean,
        "unmasked_z_drift": z_pert - z_clean,
        "kappa_subtractive": kappa,
        "crosses_tau_deadzone": (z_clean == 0.0) and (z_pert != 0.0),
    }
