"""arche_dynamics._quotient_gluing -- Compositional Chart-Gluing, Origin `Order-1` Jacobian Contraction,
Exact `RATIONAL-CELL` / `RC-G-BERN` Rational Datasheet Licensing & Two-Stage Quadrature Sleep Verifier.

Bridges `TheiaCircuit` (`theia_v1`) directly to:
  1. `AtlasKernel.Algebra.LinearDynamics` (`tendsto_norm_pow_iff_spectralRadius_lt_one`,
     `nonnormal_transient`, `schur_matrix_two_iff`) &
     `OneLawCausalEmergenceAndReadout.theia_order1_twoCycle_originEscape`,
  2. `AtlasKernel.Numerics.NativeAlgebra` (`ratio_lower_bound`, `ratio_upper_bound`,
     `bernstein_hull`), `AtlasKernel.Composition.StageChain` (`license_transfer_run`),
     `theia.core.enclosures_and_nerve` (`rational_enclosure`, `polynomial_enclosure`,
     `decide`, `entry`, `issue`, `ref_verdict`,
     `ref_containment`, `bridge`, `compose`, `validate_composition`), &
     `OneLawCausalEmergenceAndReadout.{theia_threeChannel_sharpBoxEnclosure,
     theia_ol1ChartChain_stageLicenseTransfer,theia_degreeMismatch_cubicMinusQuad_signFlip_iff}`,
  3. `OneLawCausalEmergenceAndReadout.{theia_singlePhaseSleep_consolidationPruning_impossibility,
     theia_twoPhaseQuadratureSleep_selectivePruning_and_corePreservation,
     theia_cascadedDag_darkExtinction_horizonSum,theia_serialRelay_impulseHorizon_addsAcrossRanks}`.

Strictly standalone (`stdlib + numpy` only) and `-B -O`-safe (`0` bare `assert`s).
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from typing import Any, Mapping, Sequence

import numpy as np

from . import enclosures as CT
from . import enclosures as DS
from .readout import recon_step_f32, noise_deadzone_exact
from .schema import (
    GL_EXACT,
    G_EXACT,
    TAU_EXACT,
    THEIA_SCHEMA_VERSION,
    TheiaCircuit,
    TheiaRefusal,
    coerce_circuit,
    decode_edge_meta,
    edge_factors,
    theia_check,
)


def _tarjan_sccs(n_nodes: int, adj: Mapping[int, Sequence[int]]) -> list[list[int]]:
    """Iterative Tarjan strongly-connected-components decomposition (0 recursion-limit hazard)."""
    index_counter = 0
    indices = [-1] * n_nodes
    lowlink = [0] * n_nodes
    on_stack = [False] * n_nodes
    stack: list[int] = []
    sccs: list[list[int]] = []

    for start in range(n_nodes):
        if indices[start] != -1:
            continue
        call_stack: list[tuple[int, int]] = [(start, 0)]
        indices[start] = lowlink[start] = index_counter
        index_counter += 1
        stack.append(start)
        on_stack[start] = True

        while call_stack:
            u, edge_idx = call_stack[-1]
            nbrs = adj.get(u, ())
            if edge_idx < len(nbrs):
                call_stack[-1] = (u, edge_idx + 1)
                v = int(nbrs[edge_idx])
                if indices[v] == -1:
                    indices[v] = lowlink[v] = index_counter
                    index_counter += 1
                    stack.append(v)
                    on_stack[v] = True
                    call_stack.append((v, 0))
                elif on_stack[v]:
                    if indices[v] < lowlink[u]:
                        lowlink[u] = indices[v]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[u] < lowlink[parent]:
                        lowlink[parent] = lowlink[u]
                if lowlink[u] == indices[u]:
                    comp: list[int] = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == u:
                            break
                    sccs.append(sorted(comp))
    return sccs


def audit_origin_order1_jacobian_and_strong_loops(
    csr_like: Any,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
) -> dict[str, Any]:
    """Extract the exact `Order-1` (`k = 1`, `s_e != 0`) origin Jacobian `J_0 = (g / g_L) * A_{k=1}`,
    separate high-gain feedforward DAGs (`spectral_radius == 0`, `LinearDynamics.nonnormal_transient`)
    from reciprocal `Order-1` strong loops (`theia_order1_twoCycle_originEscape`), and issue exact
    `Fraction` Schur-Jury `2x2` verdicts (`LinearDynamics.schur_matrix_two_iff`).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    g_q = CT.q(g)
    gl_q = CT.q(g_l)
    theia_check(g_q > 0 and gl_q > 0, "GLUING_PARAM", f"Expected positive g, g_l; got g={g_q}, g_l={gl_q}")
    alpha = g_q / gl_q
    alpha_f = float(alpha)

    n = csr.n_coords
    signed_pair: dict[tuple[int, int], int] = defaultdict(int)
    abs_pair: dict[tuple[int, int], int] = defaultdict(int)
    adj_sets: dict[int, set[int]] = defaultdict(set)
    n_order1_active_edges = 0
    n_higher_order_active_edges = 0

    for i in range(n):
        e_lo = int(csr.row_off[i])
        e_hi = int(csr.row_off[i + 1])
        for e_idx in range(e_lo, e_hi):
            s_e, m_e = decode_edge_meta(int(csr.edges["meta"][e_idx]))
            if s_e == 0:
                continue
            facs = edge_factors(csr.edges, e_idx)
            if len(facs) == 1:
                j0 = int(facs[0])
                signed_pair[(i, j0)] += int(s_e * m_e)
                abs_pair[(i, j0)] += int(m_e)
                adj_sets[j0].add(i)
                n_order1_active_edges += 1
            else:
                n_higher_order_active_edges += 1

    adj: dict[int, list[int]] = {u: sorted(vs) for u, vs in adj_sets.items()}
    sccs = _tarjan_sccs(n, adj)

    strong_loop_sccs: list[dict[str, Any]] = []
    unstable_sccs: list[dict[str, Any]] = []
    max_rho_j0 = 0.0
    max_rho_m0 = 0.0

    for comp in sccs:
        is_cycle = len(comp) >= 2 or (len(comp) == 1 and abs_pair.get((comp[0], comp[0]), 0) > 0)
        if not is_cycle:
            continue

        k_sz = len(comp)
        idx_of = {u: idx for idx, u in enumerate(comp)}
        j_sub = np.zeros((k_sz, k_sz), dtype=np.float64)
        m_sub = np.zeros((k_sz, k_sz), dtype=np.float64)
        for u in comp:
            for v in adj.get(u, ()):
                if v in idx_of:
                    iu = idx_of[u]
                    iv = idx_of[v]
                    # Edge u -> v contributes to row iv, col iu of J_0
                    j_sub[iv, iu] = alpha_f * float(signed_pair[(v, u)])
                    m_sub[iv, iu] = alpha_f * float(abs_pair[(v, u)])

        rho_j = float(np.max(np.abs(np.linalg.eigvals(j_sub)))) if k_sz > 0 else 0.0
        rho_m = float(np.max(np.abs(np.linalg.eigvals(m_sub)))) if k_sz > 0 else 0.0
        if rho_j > max_rho_j0:
            max_rho_j0 = rho_j
        if rho_m > max_rho_m0:
            max_rho_m0 = rho_m

        rec: dict[str, Any] = {
            "coords": comp,
            "size": k_sz,
            "spectral_radius_j0": round(rho_j, 8),
            "spectral_radius_abs_m0": round(rho_m, 8),
        }

        is_stable = rho_j < 1.0 - 1e-12
        if k_sz == 1:
            u = comp[0]
            diag_q = alpha * Fraction(signed_pair[(u, u)])
            v1 = CT.decide(
                "exact-identity",
                f"1x1 Order-1 self-loop contraction at coord {u}",
                {"abs_diag": abs(diag_q)},
                [("|J_uu| < 1", "abs_diag", "<", 1)],
            )
            is_stable = bool(v1.holds)
            rec["exact_1x1_verdict_holds"] = bool(v1.holds)
            rec["exact_diag_gain"] = str(diag_q)
        elif k_sz == 2:
            u, v = comp[0], comp[1]
            b00 = alpha * Fraction(signed_pair.get((u, u), 0))
            b01 = alpha * Fraction(signed_pair.get((u, v), 0))
            b10 = alpha * Fraction(signed_pair.get((v, u), 0))
            b11 = alpha * Fraction(signed_pair.get((v, v), 0))
            tr_q = b00 + b11
            det_q = b00 * b11 - b01 * b10
            jury_v = CT.decide(
                "exact-identity",
                f"LinearDynamics.schur_matrix_two_iff on Order-1 pair ({u}, {v})",
                {
                    "one_minus_tr_plus_det": Fraction(1) - tr_q + det_q,
                    "one_plus_tr_plus_det": Fraction(1) + tr_q + det_q,
                    "one_minus_det": Fraction(1) - det_q,
                },
                [
                    ("1 - tr + det > 0", "one_minus_tr_plus_det", ">", 0),
                    ("1 + tr + det > 0", "one_plus_tr_plus_det", ">", 0),
                    ("1 - det > 0", "one_minus_det", ">", 0),
                ],
            )
            is_stable = bool(jury_v.holds)
            pos_two_cycle_escape = (
                b01 > 0
                and b10 > 0
                and (g_q * Fraction(signed_pair.get((u, v), 0)))
                * (g_q * Fraction(signed_pair.get((v, u), 0)))
                > gl_q * gl_q
            )
            rec["schur_jury_2x2"] = {
                "holds": bool(jury_v.holds),
                "trace": str(tr_q),
                "det": str(det_q),
                "positive_two_cycle_origin_escape": bool(pos_two_cycle_escape),
            }

        rec["origin_contractive"] = is_stable
        strong_loop_sccs.append(rec)
        if not is_stable:
            unstable_sccs.append(rec)

    is_dag = len(strong_loop_sccs) == 0
    max_dag_depth = 0
    max_dag_path_gain = Fraction(0)
    max_single_hop_gain = max(
        (alpha * Fraction(m_tot) for m_tot in abs_pair.values()),
        default=Fraction(0),
    )

    if is_dag:
        # Topological order of condensed trivial SCCs: in Tarjan reverse order, edges go left -> right
        # Wait: Tarjan emits sink SCCs first, so reversed(sccs) is topological source -> sink!
        depth_dp = [0] * n
        gain_dp: list[Fraction] = [Fraction(1)] * n
        for comp in reversed(sccs):
            u = comp[0]
            if depth_dp[u] > max_dag_depth:
                max_dag_depth = depth_dp[u]
            if depth_dp[u] > 0 and gain_dp[u] > max_dag_path_gain:
                max_dag_path_gain = gain_dp[u]
            for v in adj.get(u, ()):
                cand_d = depth_dp[u] + 1
                hop_g = alpha * Fraction(abs_pair[(v, u)])
                cand_g = gain_dp[u] * hop_g
                if cand_d > depth_dp[v]:
                    depth_dp[v] = cand_d
                if cand_g > gain_dp[v]:
                    gain_dp[v] = cand_g
        max_dag_depth = max(depth_dp, default=0)
        if max_dag_depth > 0:
            max_dag_path_gain = max(
                (gain_dp[u] for u in range(n) if depth_dp[u] > 0),
                default=Fraction(0),
            )

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "n_coords": n,
        "n_order1_active_edges": n_order1_active_edges,
        "n_higher_order_active_edges": n_higher_order_active_edges,
        "is_order1_dag": is_dag,
        "origin_jacobian_contractive": len(unstable_sccs) == 0,
        "spectral_radius_j0": round(max_rho_j0, 8),
        "spectral_radius_abs_m0": round(max_rho_m0, 8),
        "max_single_hop_order1_gain": float(max_single_hop_gain),
        "max_single_hop_order1_gain_exact": str(max_single_hop_gain),
        "max_order1_dag_rank_depth": int(max_dag_depth),
        "max_order1_dag_path_gain": float(max_dag_path_gain),
        "max_order1_dag_path_gain_exact": str(max_dag_path_gain),
        "order1_strong_loop_sccs": strong_loop_sccs,
        "unstable_order1_sccs": unstable_sccs,
        "lean_backing": [
            "AtlasKernel.Algebra.LinearDynamics.tendsto_norm_pow_iff_spectralRadius_lt_one",
            "AtlasKernel.Algebra.LinearDynamics.nonnormal_transient",
            "AtlasKernel.Algebra.LinearDynamics.schur_matrix_two_iff",
            "Arche.Calculus.CausalEmergenceAndReadout.theia_order1_twoCycle_originEscape",
        ],
    }


def _interval_abs(lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
    if lo >= 0:
        return (lo, hi)
    if hi <= 0:
        return (-hi, -lo)
    return (Fraction(0), max(-lo, hi))


def _interval_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    cands = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(cands), max(cands))


def _interval_pow(iv: tuple[Fraction, Fraction], k: int) -> tuple[Fraction, Fraction]:
    lo, hi = iv
    if k == 1:
        return (lo, hi)
    if k == 2:
        if lo <= 0 <= hi:
            return (Fraction(0), max(lo * lo, hi * hi))
        c1, c2 = lo * lo, hi * hi
        return (min(c1, c2), max(c1, c2))
    # k == 3 is strictly monotone on R
    return (lo * lo * lo, hi * hi * hi)


def enclose_circuit_chart_rational(
    csr_like: Any,
    target_coords: Sequence[int],
    input_intervals: Mapping[int, tuple[Any, Any]],
    *,
    u_intervals: Mapping[int, tuple[Any, Any]] | None = None,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Compute exact `Fraction` Cost-and-Strain output enclosures over declared input boxes using:
      - `enclosures_and_nerve.polynomial_enclosure` (`RC-G-BERN`) &
        `enclosures_and_nerve.rational_enclosure` (`RATIONAL-CELL`) on coupled univariate sub-charts
        (eliminating independent-channel outer loss on shared drivers like `+4 x^2 + 6 x^3 - 4 x^2`),
      - Degree-mismatch polarity-inversion pocket detection
        (`theia_degreeMismatch_cubicMinusQuad_signFlip_iff`, e.g. `+6 x^3 - 4 x^2 < 0` on `(0, 2/3)`),
      - General multi-input 3-channel sharp box corner enclosure
        (`theia_threeChannel_sharpBoxEnclosure`).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    g_q = CT.q(g)
    gl_q = CT.q(g_l)
    tau_q = CT.q(tau)
    theia_check(g_q > 0 and gl_q > 0 and tau_q >= 0, "GLUING_PARAM", "Invalid (g, g_l, tau) parameters")

    iv_map: dict[int, tuple[Fraction, Fraction]] = {}
    for c_raw, pair in input_intervals.items():
        c = int(c_raw)
        lo_q, hi_q = CT.q(pair[0]), CT.q(pair[1])
        theia_check(
            Fraction(-1) <= lo_q <= hi_q <= Fraction(1),
            "GLUING_BOX",
            f"Input interval for coord {c} must satisfy -1 <= lo <= hi <= 1; got ({lo_q}, {hi_q})",
        )
        iv_map[c] = (lo_q, hi_q)

    u_map: dict[int, tuple[Fraction, Fraction]] = {}
    if u_intervals is not None:
        for c_raw, pair in u_intervals.items():
            c = int(c_raw)
            ulo_q, uhi_q = CT.q(pair[0]), CT.q(pair[1])
            theia_check(ulo_q <= uhi_q, "GLUING_BOX", f"Invalid u_interval at coord {c}: ({ulo_q}, {uhi_q})")
            u_map[c] = (ulo_q, uhi_q)

    coord_enclosures: dict[int, dict[str, Any]] = {}
    polarity_inversions: list[dict[str, Any]] = []

    for t_raw in target_coords:
        i = int(t_raw)
        theia_check(0 <= i < csr.n_coords, "GLUING_COORD", f"Target coord {i} out of range [0, {csr.n_coords})")
        e_lo = int(csr.row_off[i])
        e_hi = int(csr.row_off[i + 1])

        p_lo, p_hi = Fraction(0), Fraction(0)
        m_lo, m_hi = Fraction(0), Fraction(0)
        s_lo, s_hi = Fraction(0), Fraction(0)

        source_drivers: set[int] = set()
        # Net signed & total multiplicity by degree k in {1, 2, 3} when driven by a single shared source
        deg_signed = {1: 0, 2: 0, 3: 0}
        deg_denom = {1: 0, 2: 0, 3: 0}

        for e_idx in range(e_lo, e_hi):
            s_e, m_e = decode_edge_meta(int(csr.edges["meta"][e_idx]))
            facs = edge_factors(csr.edges, e_idx)
            k_e = len(facs)
            for j in facs:
                if j not in iv_map:
                    iv_map[j] = (Fraction(0), Fraction(0))
                source_drivers.add(j)

            deg_signed[k_e] += int(s_e * m_e)
            deg_denom[k_e] += int(m_e)

            # Exact product interval (grouping repeated factors so x*x uses _interval_pow!)
            counts: dict[int, int] = defaultdict(int)
            for j in facs:
                counts[j] += 1
            prod_iv = (Fraction(1), Fraction(1))
            for j, mult in counts.items():
                prod_iv = _interval_mul(prod_iv, _interval_pow(iv_map[j], mult))
            abs_iv = _interval_abs(prod_iv[0], prod_iv[1])

            mf = Fraction(m_e)
            if s_e == 0:
                s_lo += mf * abs_iv[0]
                s_hi += mf * abs_iv[1]
            else:
                signed_lo = mf * prod_iv[0] if s_e > 0 else -mf * prod_iv[1]
                signed_hi = mf * prod_iv[1] if s_e > 0 else -mf * prod_iv[0]
                # Decompose into nonnegative N+ and N- channels at endpoints
                if signed_lo >= 0:
                    p_lo += signed_lo
                    p_hi += signed_hi
                elif signed_hi <= 0:
                    m_lo += -signed_hi
                    m_hi += -signed_lo
                else:
                    # Zero-crossing edge can contribute up to signed_hi to N+ or -signed_lo to N-
                    p_hi += signed_hi
                    m_hi += -signed_lo

        # Boundary u_i contribution (treated via u = u+ - u-, |u| = u+ + u-)
        u_lo, u_hi = u_map.get(i, (Fraction(0), Fraction(0)))
        has_nonzero_u = u_lo != 0 or u_hi != 0

        # 1. Exact 3-channel sharp box corner law (`theia_threeChannel_sharpBoxEnclosure`)
        if not has_nonzero_u:
            s_for_lo = s_hi if m_hi <= p_lo else s_lo
            s_for_hi = s_lo if m_lo <= p_hi else s_hi
            raw_box_lo = (g_q * (p_lo - m_hi)) / (gl_q + g_q * (p_lo + m_hi + s_for_lo))
            raw_box_hi = (g_q * (p_hi - m_lo)) / (gl_q + g_q * (p_hi + m_lo + s_for_hi))
        else:
            # Include boundary u in scaled P/M: u + g*S = g*(P + u+/g - (M + u-/g))
            up_lo = u_lo if u_lo >= 0 else Fraction(0)
            up_hi = u_hi if u_hi >= 0 else Fraction(0)
            um_lo = -u_hi if u_hi <= 0 else Fraction(0)
            um_hi = -u_lo if u_lo <= 0 else Fraction(0)
            pe_lo, pe_hi = p_lo + up_lo / g_q, p_hi + up_hi / g_q
            me_lo, me_hi = m_lo + um_lo / g_q, m_hi + um_hi / g_q
            s_for_lo = s_hi if me_hi <= pe_lo else s_lo
            s_for_hi = s_lo if me_lo <= pe_hi else s_hi
            raw_box_lo = (g_q * (pe_lo - me_hi)) / (gl_q + g_q * (pe_lo + me_hi + s_for_lo))
            raw_box_hi = (g_q * (pe_hi - me_lo)) / (gl_q + g_q * (pe_hi + me_lo + s_for_hi))

        best_raw_lo = raw_box_lo
        best_raw_hi = raw_box_hi
        method = "three_channel_sharp_box"
        verdict: CT.Verdict

        # 2. Check degree-mismatch polarity-inversion pocket & coupled univariate RC-G-BERN / RATIONAL-CELL
        if len(source_drivers) == 1 and not has_nonzero_u:
            src = next(iter(source_drivers))
            a_q, b_q = iv_map[src]

            # Detect degree-mismatch negative pocket (`+m3 * x^3 - m2 * x^2` with c1 == 0, c2 < 0, c3 > 0)
            if deg_signed[1] == 0 and deg_signed[2] < 0 and deg_signed[3] > 0:
                thresh = Fraction(-deg_signed[2], deg_signed[3])
                overlaps_pocket = max(a_q, Fraction(0)) < min(b_q, thresh)
                inv_rec = {
                    "target_coord": i,
                    "driver_coord": src,
                    "net_degree_coeffs": dict(deg_signed),
                    "negative_pocket_upper_threshold": str(thresh),
                    "input_interval": (str(a_q), str(b_q)),
                    "overlaps_input_interval": bool(overlaps_pocket),
                }
                polarity_inversions.append(inv_rec)

            if a_q == b_q:
                x = a_q
                num_pt = g_q * (
                    Fraction(deg_signed[1]) * x
                    + Fraction(deg_signed[2]) * (x * x)
                    + Fraction(deg_signed[3]) * (x * x * x)
                )
                den_pt = gl_q + g_q * (
                    Fraction(deg_denom[1]) * abs(x)
                    + Fraction(deg_denom[2]) * (x * x)
                    + Fraction(deg_denom[3]) * abs(x * x * x)
                )
                pt_val = num_pt / den_pt
                best_raw_lo = best_raw_hi = pt_val
                method = "exact_rational_point"
                verdict = CT.decide(
                    "exact-identity",
                    "OneLawCausalEmergenceAndReadout.theia_threeChannel_sharpBoxEnclosure",
                    {"raw_lo": best_raw_lo, "raw_hi": best_raw_hi},
                    [("point interval valid", "raw_lo", "<=", best_raw_hi)],
                )
            elif a_q >= 0:
                num_poly = [
                    Fraction(0),
                    g_q * Fraction(deg_signed[1]),
                    g_q * Fraction(deg_signed[2]),
                    g_q * Fraction(deg_signed[3]),
                ]
                den_poly = [
                    gl_q,
                    g_q * Fraction(deg_denom[1]),
                    g_q * Fraction(deg_denom[2]),
                    g_q * Fraction(deg_denom[3]),
                ]
                bern_v = CT.polynomial_enclosure(num_poly, a_q, b_q, degree=3)
                rat_v = CT.rational_enclosure(num_poly, den_poly, a_q, b_q, degree=3)
                if rat_v.holds:
                    best_raw_lo = CT.q(rat_v.emitted["lo"])
                    best_raw_hi = CT.q(rat_v.emitted["hi"])
                    method = "RATIONAL-CELL_bernstein_rational_hull"
                    verdict = rat_v
                else:
                    verdict = bern_v
            else:
                verdict = CT.decide(
                    "composed-enclosure",
                    "OneLawCausalEmergenceAndReadout.theia_threeChannel_sharpBoxEnclosure",
                    {"raw_lo": best_raw_lo, "raw_hi": best_raw_hi},
                    [("lower <= upper", "raw_lo", "<=", best_raw_hi)],
                )
        else:
            verdict = CT.decide(
                "composed-enclosure",
                "OneLawCausalEmergenceAndReadout.theia_threeChannel_sharpBoxEnclosure",
                {"raw_lo": best_raw_lo, "raw_hi": best_raw_hi},
                [("lower <= upper", "raw_lo", "<=", best_raw_hi)],
            )

        out_lo = noise_deadzone_exact(tau_q, best_raw_lo)
        out_hi = noise_deadzone_exact(tau_q, best_raw_hi)
        coord_enclosures[i] = {
            "coord": i,
            "method": method,
            "raw_interval_exact": (str(best_raw_lo), str(best_raw_hi)),
            "output_interval_exact": (str(out_lo), str(out_hi)),
            "output_interval_float": (float(out_lo), float(out_hi)),
            "output_lo": out_lo,
            "output_hi": out_hi,
            "verdict": verdict,
            "verdict_holds": bool(verdict.holds),
        }

    # Joint outer box across all requested target_coords
    all_los = [rec["output_lo"] for rec in coord_enclosures.values()]
    all_his = [rec["output_hi"] for rec in coord_enclosures.values()]
    joint_lo = min(all_los) if all_los else Fraction(0)
    joint_hi = max(all_his) if all_his else Fraction(0)

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "target_coords": [int(c) for c in target_coords],
        "coord_enclosures": coord_enclosures,
        "joint_output_interval_exact": (str(joint_lo), str(joint_hi)),
        "joint_output_lo": joint_lo,
        "joint_output_hi": joint_hi,
        "polarity_inversions": polarity_inversions,
        "has_polarity_inversion_on_domain": any(
            rec["overlaps_input_interval"] for rec in polarity_inversions
        ),
    }


def issue_circuit_chart_datasheet(
    chart_name: str,
    csr_like: Any,
    *,
    target_coords: Sequence[int],
    input_intervals: Mapping[int, tuple[Any, Any]],
    consumer_class: str,
    admitted_domain_statement: str = "",
    u_intervals: Mapping[int, tuple[Any, Any]] | None = None,
    provenance_date: str = "2026-12-22",
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Enclose a Cost-and-Strain foundry/organ chart in exact `Fraction` arithmetic and issue a
    validated `recovered-component-datasheet/v1` entry (`datasheet.issue`).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    enc = enclose_circuit_chart_rational(
        csr,
        target_coords,
        input_intervals,
        u_intervals=u_intervals,
        g=g,
        g_l=g_l,
        tau=tau,
    )
    out_lo: Fraction = enc["joint_output_lo"]
    out_hi: Fraction = enc["joint_output_hi"]

    cert_refs: list[dict[str, Any]] = []
    cert_ids: list[str] = []
    for c in enc["target_coords"]:
        cid = f"enc-coord-{c}"
        cert_refs.append(
            DS.ref_verdict(
                cid,
                enc["coord_enclosures"][c]["verdict"],
                "sufficient",
                f"exact rational Cost-and-Strain output enclosure for coord {c}",
            )
        )
        cert_ids.append(cid)

    in_desc = ", ".join(
        f"z[{int(k)}] in [{CT.q(v[0])}, {CT.q(v[1])}]" for k, v in sorted(input_intervals.items())
    )
    adm_stmt = admitted_domain_statement or f"chart inputs satisfy {in_desc}"
    subject = {
        "graph": csr.name,
        "chart": chart_name,
        "target_coords": [int(c) for c in target_coords],
    }

    raw_entry = DS.entry(
        name=f"theia-chart/{chart_name}",
        kind="cost-and-strain-chart",
        grain="architectural-map",
        partition=f"coords {list(enc['target_coords'])} of {csr.name}",
        subject=subject,
        source={"domain": adm_stmt, "semantics": "F_R"},
        admission={
            "grade": "sufficient",
            "statement": adm_stmt,
            "certificates": list(cert_ids),
            "refusal_meaning": "inputs outside the declared chart interval are uncertified, not refuted",
        },
        observable_state=[
            {
                "consumer_class": consumer_class,
                "consumer_kind": "interface",
                "required_state": f"z_next in [{out_lo}, {out_hi}]",
                "grade": "sufficient",
                "certificates": list(cert_ids),
            }
        ],
        update_law={
            "kind": "cost-and-strain-rational-step",
            "statement": f"noise_deadzone((u + g*S(z)) / (g_L + |u| + g*D(z))) on {chart_name}",
        },
        future_contract={
            "statement": f"chart {chart_name} lands inside [{out_lo}, {out_hi}] on every admitted input",
            "scope": "one synchronous Cost-and-Strain substep over the declared input box",
        },
        certificates=cert_refs,
        arithmetic={"semantics": "F_R"},
        nonclaims=[
            "architectural-map enclosure claims no standalone whole-system behavioral choice",
            "outer rational box enclosure does not claim surjectivity onto every point of [lo, hi]",
        ],
        premises=[
            {
                "id": "P_BOX",
                "status": "typed",
                "statement": f"upstream trajectories enter {chart_name} inside ({in_desc})",
            }
        ],
        provenance={
            "producer": "theia.core.quotient",
            "owner": "theia.core.quotient",
            "date": provenance_date,
            "parents": [],
        },
    )
    issued = DS.issue(raw_entry)
    return {
        "chart_name": chart_name,
        "datasheet": issued,
        "output_lo": out_lo,
        "output_hi": out_hi,
        "output_interval_exact": (str(out_lo), str(out_hi)),
        "enclosure": enc,
    }


def compose_circuit_chart_datasheets(
    producer_bundle: Mapping[str, Any],
    consumer_bundle: Mapping[str, Any],
    *,
    consumer_admitted_interval: tuple[Any, Any],
    bridge_name: str = "chart_boundary",
) -> dict[str, Any]:
    """Certify producer-to-consumer chart-boundary basin landing (`[prod_lo, prod_hi] <= [adm_lo, adm_hi]`,
    `StageChain.license_transfer_run` / `theia_ol1ChartChain_stageLicenseTransfer`) using an exact
    `"contract-license"` `Verdict` bound by `datasheet.ref_containment` and composed through
    `datasheet.compose` + `datasheet.validate_composition`.
    """
    prod_ds = producer_bundle["datasheet"]
    cons_ds = consumer_bundle["datasheet"]
    prod_lo = CT.q(producer_bundle["output_lo"])
    prod_hi = CT.q(producer_bundle["output_hi"])
    adm_lo = CT.q(consumer_admitted_interval[0])
    adm_hi = CT.q(consumer_admitted_interval[1])
    theia_check(adm_lo <= adm_hi, "GLUING_BOX", f"Invalid consumer_admitted_interval: ({adm_lo}, {adm_hi})")

    lic_verdict = CT.decide(
        "contract-license",
        "OneLawCausalEmergenceAndReadout.theia_ol1ChartChain_stageLicenseTransfer",
        {
            "prod_lo": prod_lo,
            "prod_hi": prod_hi,
            "adm_lo": adm_lo,
            "adm_hi": adm_hi,
            "lower_margin": prod_lo - adm_lo,
            "upper_margin": adm_hi - prod_hi,
        },
        [
            ("producer lower bound clears consumer basin floor", "lower_margin", ">=", 0),
            ("producer upper bound stays below consumer basin ceiling", "upper_margin", ">=", 0),
        ],
    )

    port_row = prod_ds["observable_state"][0]
    adm_row = cons_ds["admission"]
    cov_ref = DS.ref_containment("cover-ideal", lic_verdict, port_row, adm_row, start="ideal")
    br = DS.bridge(bridge_name, "input", port_row, adm_row, [cov_ref])

    try:
        composed = DS.compose(prod_ds, cons_ds, br)
        DS.validate_composition(composed, prod_ds, cons_ds, br)
        return {
            "holds": True,
            "license_verdict": lic_verdict,
            "bridge": br,
            "composed_datasheet": composed,
            "refusal_code": None,
            "refusal_detail": None,
            "producer_interval_exact": (str(prod_lo), str(prod_hi)),
            "consumer_admitted_interval_exact": (str(adm_lo), str(adm_hi)),
            "lower_margin_exact": str(prod_lo - adm_lo),
            "upper_margin_exact": str(adm_hi - prod_hi),
        }
    except CT.Refusal as exc:
        return {
            "holds": False,
            "license_verdict": lic_verdict,
            "bridge": br,
            "composed_datasheet": None,
            "refusal_code": exc.code,
            "refusal_detail": str(exc),
            "producer_interval_exact": (str(prod_lo), str(prod_hi)),
            "consumer_admitted_interval_exact": (str(adm_lo), str(adm_hi)),
            "lower_margin_exact": str(prod_lo - adm_lo),
            "upper_margin_exact": str(adm_hi - prod_hi),
        }


def _measure_isolated_chart_dark_ticks(
    csr: TheiaCircuit,
    chart_coords: Sequence[int],
    *,
    max_probe_steps: int = 64,
) -> int:
    """Measure isolated dark-extinction horizon of `chart_coords` when all external coordinates are held at `0`."""
    c_set = {int(c) for c in chart_coords}
    z = np.zeros(csr.n_coords, dtype=np.float32)
    for c in c_set:
        if c not in set(int(x) for x in csr.sens_idx.tolist()):
            z[c] = np.float32(0.75)
    u_zero = np.zeros(int(csr.sens_idx.size), dtype=np.float32)
    mask = np.zeros(csr.n_coords, dtype=bool)
    for c in c_set:
        mask[c] = True

    if not bool(np.any(z[mask] != 0.0)):
        return 0
    for step in range(1, max_probe_steps + 1):
        z_next = recon_step_f32(csr, z, u_zero)["z_recon"]
        z = np.where(mask, z_next, np.float32(0.0))
        if float(np.max(np.abs(z[mask]))) == 0.0:
            return step
    return max_probe_steps + 1


def audit_cascaded_dark_horizon_and_control_orthogonality(
    csr_like: Any,
    *,
    chart_partitions: Mapping[str, Mapping[str, Any]] | None = None,
    dark_zero_gated_coords: Sequence[int] = (),
    max_dark_ticks_budget: int = 20,
    deep_latch_coords: Sequence[int] = (),
    surface_latch_coords: Sequence[int] = (),
    m_deep_core: Fraction = Fraction(7),
    m_surface_core: Fraction = Fraction(7),
    control_phase_schedule: Sequence[Mapping[str, Any]] | None = None,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
) -> dict[str, Any]:
    """Audit two global temporal-composition invariants on `TheiaCircuit`:
      1. Cascaded Dark-Relaxation DAG Waterfall (`theia_cascadedDag_darkExtinction_horizonSum` &
         `theia_serialRelay_impulseHorizon_addsAcrossRanks`): computes the longest-path sum of
         per-chart dark-extinction budgets across dark-transmitting inter-chart edges.
      2. Two-Stage Sleep Consolidation-Pruning Quadrature (`theia_singlePhaseSleep_consolidationPruning_impossibility`
         & `theia_twoPhaseQuadratureSleep_selectivePruning_and_corePreservation`): verifies that
         neuromodulatory deep-plasticity shunts (`D_deep`) and global surface-pruning shunts (`D_surf`)
         do not share a common driver or fire simultaneously during offline pruning, and checks
         wake-tag anchoring during offline `SWR` consolidation.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    g_q = CT.q(g)
    gl_q = CT.q(g_l)
    faults: list[dict[str, Any]] = []

    # --- Part A: Cascaded Dark-Relaxation DAG Waterfall ---
    dark_zero_set = {int(c) for c in dark_zero_gated_coords} | {int(c) for c in csr.sens_idx.tolist()}
    chart_ticks: dict[str, int] = {}
    coord_to_chart: dict[int, str] = {}
    chart_names: list[str] = []

    if chart_partitions:
        chart_names = list(chart_partitions.keys())
        for cname, spec in chart_partitions.items():
            coords = [int(c) for c in spec["coords"]]
            for c in coords:
                coord_to_chart[c] = cname
            if "dark_clear_ticks" in spec and spec["dark_clear_ticks"] is not None:
                chart_ticks[cname] = int(spec["dark_clear_ticks"])
            else:
                chart_ticks[cname] = _measure_isolated_chart_dark_ticks(csr, coords)

    chart_idx = {cname: idx for idx, cname in enumerate(chart_names)}
    chart_adj_sets: dict[int, set[int]] = defaultdict(set)
    inter_chart_edges: list[tuple[str, str]] = []

    if chart_names:
        for i in range(csr.n_coords):
            dst_chart = coord_to_chart.get(i)
            if dst_chart is None:
                continue
            e_lo = int(csr.row_off[i])
            e_hi = int(csr.row_off[i + 1])
            for e_idx in range(e_lo, e_hi):
                s_e, _m_e = decode_edge_meta(int(csr.edges["meta"][e_idx]))
                if s_e == 0:
                    continue
                facs = edge_factors(csr.edges, e_idx)
                # An edge gated multiplicatively by a coordinate that is identically 0 in darkness
                # (e.g. waking sensory bus / waking probe in `out = probe * (wm0 + wm1)`) cannot
                # transmit transient wake tails across dark ranks!
                if any(j in dark_zero_set for j in facs):
                    continue
                for j in facs:
                    src_chart = coord_to_chart.get(j)
                    if src_chart is not None and src_chart != dst_chart:
                        u_c = chart_idx[src_chart]
                        v_c = chart_idx[dst_chart]
                        if v_c not in chart_adj_sets[u_c]:
                            chart_adj_sets[u_c].add(v_c)
                            inter_chart_edges.append((src_chart, dst_chart))

    c_sccs = _tarjan_sccs(len(chart_names), {u: sorted(vs) for u, vs in chart_adj_sets.items()})
    comp_of = {}
    for cid, comp in enumerate(c_sccs):
        for u in comp:
            comp_of[u] = cid

    comp_weight = [sum(chart_ticks[chart_names[u]] for u in comp) for comp in c_sccs]
    comp_adj: dict[int, set[int]] = defaultdict(set)
    for u, vs in chart_adj_sets.items():
        for v in vs:
            if comp_of[u] != comp_of[v]:
                comp_adj[comp_of[u]].add(comp_of[v])

    dp_ticks = list(comp_weight)
    dp_prev = [-1] * len(c_sccs)
    # Tarjan emits sink SCCs first, so reversed(range(len(c_sccs))) is topological source -> sink
    for cid in range(len(c_sccs) - 1, -1, -1):
        for nxt in sorted(comp_adj.get(cid, ())):
            cand = dp_ticks[cid] + comp_weight[nxt]
            if cand > dp_ticks[nxt]:
                dp_ticks[nxt] = cand
                dp_prev[nxt] = cid

    worst_dark_ticks = max(dp_ticks, default=0)
    critical_path_charts: list[str] = []
    if dp_ticks:
        end_cid = max(range(len(dp_ticks)), key=lambda idx: dp_ticks[idx])
        chain_cids: list[int] = []
        cur = end_cid
        while cur != -1:
            chain_cids.append(cur)
            cur = dp_prev[cur]
        chain_cids.reverse()
        for cid in chain_cids:
            critical_path_charts.extend(chart_names[u] for u in c_sccs[cid])

    if worst_dark_ticks > int(max_dark_ticks_budget):
        faults.append(
            {
                "code": "DARK_HORIZON_WATERFALL_EXCEEDED",
                "worst_cascaded_dark_ticks": int(worst_dark_ticks),
                "budget_ticks": int(max_dark_ticks_budget),
                "critical_waterfall_path": critical_path_charts,
            }
        )

    # --- Part B: Two-Stage Sleep Consolidation-Pruning Quadrature ---
    deep_set = {int(c) for c in deep_latch_coords}
    surf_set = {int(c) for c in surface_latch_coords}

    def _collect_shunt_drivers(targets: set[int]) -> dict[int, list[tuple[int, tuple[int, ...]]]]:
        drivers: dict[int, list[tuple[int, tuple[int, ...]]]] = defaultdict(list)
        for i in sorted(targets):
            if not (0 <= i < csr.n_coords):
                continue
            for e_idx in range(int(csr.row_off[i]), int(csr.row_off[i + 1])):
                s_e, m_e = decode_edge_meta(int(csr.edges["meta"][e_idx]))
                if s_e == 0:
                    facs = tuple(edge_factors(csr.edges, e_idx))
                    for j in set(facs):
                        drivers[j].append((int(m_e), facs))
        return drivers

    deep_shunt_drivers = _collect_shunt_drivers(deep_set)
    surf_shunt_drivers = _collect_shunt_drivers(surf_set)
    shared_shunt_drivers = sorted(set(deep_shunt_drivers.keys()) & set(surf_shunt_drivers.keys()))
    prune_only_drivers = sorted(set(surf_shunt_drivers.keys()) - set(deep_shunt_drivers.keys()))

    if deep_set and surf_set and shared_shunt_drivers and not prune_only_drivers:
        faults.append(
            {
                "code": "SHARED_SURFACE_DEEP_PRUNE_DRIVER",
                "shared_drivers": shared_shunt_drivers,
                "detail": "Every surface-pruning shunt driver also shunts deep cores (no orthogonal Phase-2 prune bus)",
            }
        )

    d_deep_erase_thresh = CT.q(m_deep_core) / Fraction(4) - gl_q / g_q
    d_surf_prune_thresh = CT.q(m_surface_core) / Fraction(4) - gl_q / g_q

    coactive_collision_steps: list[int] = []
    unanchored_swr_steps: list[int] = []
    valid_prune_phase_steps: list[int] = []

    if control_phase_schedule is not None:
        for step_idx, phase in enumerate(control_phase_schedule):
            d_deep_val = CT.q(phase.get("d_deep_shunt", 0))
            d_surf_val = CT.q(phase.get("d_surf_shunt", 0))
            swr_active = bool(phase.get("swr_replay_active", d_deep_val > 0))
            wake_anchored = bool(phase.get("wake_tag_anchored", True))

            deep_revisable = d_deep_val > d_deep_erase_thresh
            surf_pruning = d_surf_val > d_surf_prune_thresh

            if deep_revisable and surf_pruning:
                coactive_collision_steps.append(step_idx)
            elif surf_pruning and d_deep_val == 0:
                valid_prune_phase_steps.append(step_idx)

            if swr_active and not wake_anchored:
                unanchored_swr_steps.append(step_idx)

    if coactive_collision_steps:
        faults.append(
            {
                "code": "SINGLE_PHASE_CONSOLIDATION_PRUNING_COLLISION",
                "steps": coactive_collision_steps,
                "d_deep_erase_threshold_exact": str(d_deep_erase_thresh),
                "d_surf_prune_threshold_exact": str(d_surf_prune_thresh),
            }
        )
    if unanchored_swr_steps:
        faults.append(
            {
                "code": "UNANCHORED_OFFLINE_SWR_REPLAY",
                "steps": unanchored_swr_steps,
            }
        )

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "chart_dark_ticks": chart_ticks,
        "inter_chart_dark_edges": inter_chart_edges,
        "worst_cascaded_dark_ticks": int(worst_dark_ticks),
        "max_dark_ticks_budget": int(max_dark_ticks_budget),
        "critical_waterfall_path": critical_path_charts,
        "dark_waterfall_within_budget": worst_dark_ticks <= int(max_dark_ticks_budget),
        "deep_shunt_drivers": sorted(deep_shunt_drivers.keys()),
        "surface_shunt_drivers": sorted(surf_shunt_drivers.keys()),
        "prune_only_drivers": prune_only_drivers,
        "shared_shunt_drivers": shared_shunt_drivers,
        "d_deep_erase_threshold_exact": str(d_deep_erase_thresh),
        "d_surf_prune_threshold_exact": str(d_surf_prune_thresh),
        "coactive_collision_steps": coactive_collision_steps,
        "unanchored_swr_steps": unanchored_swr_steps,
        "valid_quadrature_prune_steps": valid_prune_phase_steps,
        "sleep_quadrature_orthogonal": len(coactive_collision_steps) == 0 and len(unanchored_swr_steps) == 0,
        "faults": faults,
        "all_green": len(faults) == 0,
        "lean_backing": [
            "Arche.Calculus.CausalEmergenceAndReadout.theia_singlePhaseSleep_consolidationPruning_impossibility",
            "Arche.Calculus.CausalEmergenceAndReadout.theia_twoPhaseQuadratureSleep_selectivePruning_and_corePreservation",
            "Arche.Calculus.CausalEmergenceAndReadout.theia_cascadedDag_darkExtinction_horizonSum",
            "Arche.Calculus.CausalEmergenceAndReadout.theia_serialRelay_impulseHorizon_addsAcrossRanks",
        ],
    }


def verify_circuit_chart_gluing(
    csr_like: Any,
    *,
    chart_partitions: Mapping[str, Mapping[str, Any]] | None = None,
    dark_zero_gated_coords: Sequence[int] = (),
    max_dark_ticks_budget: int = 20,
    deep_latch_coords: Sequence[int] = (),
    surface_latch_coords: Sequence[int] = (),
    control_phase_schedule: Sequence[Mapping[str, Any]] | None = None,
    chart_compositions: Sequence[Mapping[str, Any]] = (),
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Unified pre-flight STBA chart-gluing verifier for Cost-and-Strain connectomes (`theia_v1`)."""
    csr: TheiaCircuit = coerce_circuit(csr_like)
    jac = audit_origin_order1_jacobian_and_strong_loops(csr, g=g, g_l=g_l)
    horizon_and_sleep = audit_cascaded_dark_horizon_and_control_orthogonality(
        csr,
        chart_partitions=chart_partitions,
        dark_zero_gated_coords=dark_zero_gated_coords,
        max_dark_ticks_budget=max_dark_ticks_budget,
        deep_latch_coords=deep_latch_coords,
        surface_latch_coords=surface_latch_coords,
        control_phase_schedule=control_phase_schedule,
        g=g,
        g_l=g_l,
    )

    faults: list[dict[str, Any]] = list(horizon_and_sleep["faults"])
    if not jac["origin_jacobian_contractive"]:
        faults.append(
            {
                "code": "ORDER1_STRONG_LOOP_UNSTABLE",
                "unstable_sccs": jac["unstable_order1_sccs"],
            }
        )

    composition_results: list[dict[str, Any]] = []
    for idx, comp_spec in enumerate(chart_compositions):
        res = compose_circuit_chart_datasheets(
            comp_spec["producer"],
            comp_spec["consumer"],
            consumer_admitted_interval=comp_spec["consumer_admitted_interval"],
            bridge_name=str(comp_spec.get("bridge_name", f"bridge_{idx}")),
        )
        composition_results.append(res)
        if not res["holds"]:
            faults.append(
                {
                    "code": "CHART_BASIN_COVERAGE_REFUSED",
                    "bridge_name": str(comp_spec.get("bridge_name", f"bridge_{idx}")),
                    "refusal_detail": res["refusal_detail"],
                    "producer_interval_exact": res["producer_interval_exact"],
                    "consumer_admitted_interval_exact": res["consumer_admitted_interval_exact"],
                }
            )
        if comp_spec["producer"]["enclosure"]["has_polarity_inversion_on_domain"]:
            faults.append(
                {
                    "code": "DEGREE_MISMATCH_POLARITY_INVERSION",
                    "chart_name": comp_spec["producer"]["chart_name"],
                    "polarity_inversions": comp_spec["producer"]["enclosure"]["polarity_inversions"],
                }
            )

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "graph_name": csr.name,
        "origin_order1_jacobian": jac,
        "dark_waterfall_and_sleep_quadrature": horizon_and_sleep,
        "chart_compositions": composition_results,
        "faults": faults,
        "all_green": len(faults) == 0,
    }


# ======================================================================================
# Exact Reciprocal Koopman Eigenfunction & Kadanoff RG Lumpability
# ======================================================================================

def audit_reciprocal_koopman_eigenfunction(
    m_mult: int = 8,
    *,
    z_samples: Sequence[Fraction | float | str] = (
        Fraction(1, 10),
        Fraction(1, 4),
        Fraction(3, 5),
        Fraction(19, 20),
    ),
    steps: int = 12,
) -> dict[str, Any]:
    """verified & verified (`OneLawSteeringFoundationsPart15.lean`):
    Verify exact `Fraction(0)` multi-step closure of the 2D projective reciprocal Koopman
    eigenfunction `psi(z) = 1/z - m / (m - a)` (`lambda = a / m = 16 / (11 m)`) on the `tau = 0`
    divisive hyperbolic map `F(z) = m z / (a + m z)`, and contrast against degree-1 linear DMD
    Carleman truncation failure.
    """
    m_rat = Fraction(int(m_mult), 1)
    a_rat = GL_EXACT / G_EXACT  # 16 / 11
    theia_check(m_rat > a_rat, "KOOPMAN-MULT", f"Require supercritical m > a=16/11, got m={m_mult}")
    lam = a_rat / m_rat
    z_star = (m_rat - a_rat) / m_rat
    inv_fp = Fraction(1, 1) / z_star

    def _f_k1(zv: Fraction) -> Fraction:
        return (m_rat * zv) / (a_rat + m_rat * zv)

    def _psi(zv: Fraction) -> Fraction:
        return (Fraction(1, 1) / zv) - inv_fp

    max_recip_res = Fraction(0)
    for raw_z in z_samples:
        z0 = raw_z if isinstance(raw_z, Fraction) else Fraction(str(raw_z))
        theia_check(Fraction(0) < z0 < Fraction(1), "KOOPMAN-Z0", f"Require z in (0, 1), got {z0}")
        psi0 = _psi(z0)
        zt = z0
        for t in range(int(steps)):
            res = abs(_psi(zt) - (lam ** t) * psi0)
            if res > max_recip_res:
                max_recip_res = res
            zt = _f_k1(zt)
    theia_check(max_recip_res == Fraction(0), "KOOPMAN-RES", f"Nonzero reciprocal Koopman residual: {max_recip_res}")

    # Contrast: standard degree-1 linear DMD observable {1, z - z*} calibrated at z_fit = 1/4 fails at z_probe = 1/10
    z_fit = Fraction(1, 4)
    lam_dmd1 = (_f_k1(z_fit) - z_star) / (z_fit - z_star)
    z_probe = Fraction(1, 10)
    dmd1_err = abs((_f_k1(z_probe) - z_star) - lam_dmd1 * (z_probe - z_star))
    theia_check(dmd1_err > Fraction(5, 100), "KOOPMAN-DMD-ERR", "Expected degree-1 DMD truncation error > 0.05")

    return {
        "status": "CERTIFIED_EXACT_KOOPMAN",
        "m_mult": int(m_mult),
        "fixed_point_exact": f"{z_star.numerator}/{z_star.denominator}",
        "eigenvalue_lambda_exact": f"{lam.numerator}/{lam.denominator}",
        "reciprocal_max_residual_exact": str(max_recip_res),
        "planted_degree1_dmd_truncation_err": round(float(dmd1_err), 6),
        "theorem": "AtlasTheory.OrganismDynamics.OneLawSteeringFoundationsPart15.r62_reciprocal_projective_koopman_exact_eigenfunction",
    }


def audit_kadanoff_rg_block_lumpability(
    micro_csr_like: Any,
    macro_csr_like: Any,
    block_map: Sequence[int],
    *,
    z_macro_init: Sequence[Fraction | float | str] | None = None,
    u_macro: Sequence[Fraction | float | str] | None = None,
    steps: int = 6,
) -> dict[str, Any]:
    """verified (`OneLawSteeringFoundationsPart18.lean`):
    Certify exact real-space Renormalization Group (`RG`) block-fibration lumpability
    `pi o F_micro == F_macro o pi` between an `N_micro`-coordinate `TheiaCircuit` and an
    `N_macro`-coordinate quotient `TheiaCircuit` in both exact `Fraction` and IEEE-754 `float32`,
    plus 1-scale `shrinkTau` UV micro-noise `0.0` decimation.
    """
    from .readout import recon_step_exact
    from .schema import csr_to_exact_incoming

    c_mic = coerce_circuit(micro_csr_like)
    c_mac = coerce_circuit(macro_csr_like)
    n_mic = int(c_mic.n_coords)
    n_mac = int(c_mac.n_coords)
    pi = [int(b) for b in block_map]
    theia_check(len(pi) == n_mic and all(0 <= b < n_mac for b in pi), "KADANOFF-PI", "Invalid block_map for micro/macro CSRs")

    inc_mic = csr_to_exact_incoming(c_mic)
    inc_mac = csr_to_exact_incoming(c_mac)

    # Static fiber fan-in balance audit: push forward every micro row `i` under `pi` and match `inc_mac[pi[i]]`
    imbalanced_micro_coords: list[int] = []
    for b in range(n_mac):
        mac_sig: dict[tuple[int, tuple[int, ...]], int] = defaultdict(int)
        for e in inc_mac[b]:
            mac_sig[(e.sign, tuple(sorted(e.factors)))] += int(e.mult)
        for i in range(n_mic):
            if pi[i] != b:
                continue
            mic_push: dict[tuple[int, tuple[int, ...]], int] = defaultdict(int)
            for e in inc_mic[i]:
                pushed_facs = tuple(sorted(pi[j] for j in e.factors))
                mic_push[(e.sign, pushed_facs)] += int(e.mult)
            if dict(mic_push) != dict(mac_sig):
                imbalanced_micro_coords.append(i)

    z_mac = (
        [Fraction(2 + (b % 5), 10) for b in range(n_mac)]
        if z_macro_init is None
        else [(v if isinstance(v, Fraction) else Fraction(str(v))) for v in z_macro_init]
    )
    u_mac = (
        [Fraction(0)] * n_mac
        if u_macro is None
        else [(v if isinstance(v, Fraction) else Fraction(str(v))) for v in u_macro]
    )
    theia_check(len(z_mac) == n_mac and len(u_mac) == n_mac, "KADANOFF-MACRO-LEN", "Macro z/u length mismatch")

    z_mic = [z_mac[pi[i]] for i in range(n_mic)]
    u_mic = [u_mac[pi[i]] for i in range(n_mic)]

    max_exact_commutator = Fraction(0)
    for _t in range(max(1, min(8, int(steps)))):
        z_mac = list(recon_step_exact(inc_mac, z_mac, u_mac)["z_recon"])
        z_mic = list(recon_step_exact(inc_mic, z_mic, u_mic)["z_recon"])
        for i in range(n_mic):
            diff = abs(z_mic[i] - z_mac[pi[i]])
            if diff > max_exact_commutator:
                max_exact_commutator = diff

    # Float32 16-step trajectory commutation
    zf_mac = np.array([float(v) for v in (z_macro_init or [Fraction(2 + (b % 5), 10) for b in range(n_mac)])], dtype=np.float32)
    zf_mic = np.array([zf_mac[pi[i]] for i in range(n_mic)], dtype=np.float32)
    uf_mac = np.array([float(v) for v in u_mac], dtype=np.float32)
    uf_mic = np.array([uf_mac[pi[i]] for i in range(n_mic)], dtype=np.float32)
    max_f32_commutator = 0.0
    for _ in range(16):
        zf_mac = recon_step_f32(c_mac, zf_mac, uf_mac)["z_recon"]
        zf_mic = recon_step_f32(c_mic, zf_mic, uf_mic)["z_recon"]
        for i in range(n_mic):
            max_f32_commutator = max(max_f32_commutator, abs(float(zf_mic[i]) - float(zf_mac[pi[i]])))

    # 1-scale Order-2 Kadanoff shrinkTau UV micro-noise exact-0 decimation check
    a_rg = GL_EXACT / G_EXACT
    uv_eps = Fraction(1, 5000)
    uv_decimated = noise_deadzone_exact(TAU_EXACT, (Fraction(8) * uv_eps * uv_eps) / (a_rg + Fraction(8) * uv_eps * uv_eps))

    exact_lumpable = (len(imbalanced_micro_coords) == 0 and max_exact_commutator == Fraction(0))
    return {
        "status": "CERTIFIED_EXACT_RG_QUOTIENT" if exact_lumpable else "FIBER_SHEAR_DETECTED",
        "n_micro": n_mic,
        "n_macro": n_mac,
        "exact_lumpable": exact_lumpable,
        "imbalanced_micro_coords": imbalanced_micro_coords,
        "exact_commutator_residual": str(max_exact_commutator),
        "f32_16step_max_commutator_drift": float(f"{max_f32_commutator:.3e}"),
        "uv_micro_noise_1scale_decimated_exact": str(uv_decimated),
        "theorem": "AtlasTheory.OrganismDynamics.OneLawSteeringFoundationsPart18.r74_exact_block_fibration_renormalization_commutation",
    }
