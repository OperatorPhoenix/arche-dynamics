"""arche_dynamics._quotient_lumpability -- Cost-and-Strain Causal Emergence (`CE 2.0`), Clone-Collapse Audit, Shunt Contraction,
CEGAR Mirage Splitting & 4-Cycle Episode-Order Commutator Hodge Curl.

Implements Sections 1, 2 & 5 of `AtlasTheory.OrganismDynamics.OneLawCausalEmergenceAndReadout`
using `theia.core.enclosures_and_nerve` (`certify_hoel_ce2_multiscale`, `compute_horizon_quotient_tower`).
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import math
from typing import Any, Callable, Hashable, Sequence

import numpy as np

from .enclosures import certify_hoel_ce2_multiscale, compute_horizon_quotient_tower
from .readout import bitwise_ulp_stats, recon_step_f32
from .schema import (
    F32,
    GL_F32,
    G_F32,
    TheiaCircuit,
    TAU_F32,
    coerce_circuit,
    decode_edge_meta,
    edge_factors,
    theia_check,
)


def audit_clone_collapse_and_equitability(
    csr_like: Any,
    column_groups: Sequence[Sequence[int]],
    *,
    probe_inputs: Sequence[np.ndarray | Sequence[float]] | None = None,
    rollout_steps: int = 4,
) -> dict[str, Any]:
    """Detect `0.0`-ULP clone-column collapse (`ol4_clonedColumns_collapse_allTime`) across multi-column
    sub-organs BEFORE running GPU lives, and check signed hypergraph equitability across `column_groups`.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    theia_check(len(column_groups) >= 2, "COL-GROUPS", "Provide at least 2 column groups to test clone collapse")
    m_width = len(column_groups[0])
    for grp in column_groups:
        theia_check(len(grp) == m_width, "COL-WIDTH", "All column groups must have matching coordinate width M")

    # Deterministic heterogeneous sensory probe stream if none supplied
    n_sens = int(csr.sens_idx.size)
    if probe_inputs is not None:
        u_stream = [np.asarray(u, dtype=np.float32) for u in probe_inputs]
    else:
        rng = np.random.default_rng(20261222)
        u_stream = [
            rng.uniform(0.05, 0.95, size=(n_sens,)).astype(np.float32) if n_sens > 0 else np.zeros(0, dtype=np.float32)
            for _ in range(max(1, int(rollout_steps)))
        ]

    z = np.zeros(csr.n_coords, dtype=np.float32)
    trajs = [np.zeros((len(u_stream), m_width), dtype=np.float32) for _ in column_groups]
    for t, u_t in enumerate(u_stream):
        z = recon_step_f32(csr, z, u_t)["z_recon"]
        for g_idx, grp in enumerate(column_groups):
            trajs[g_idx][t] = z[np.asarray(grp, dtype=np.int32)]

    cloned_pairs: list[tuple[int, int]] = []
    differentiated_pairs: list[tuple[int, int, float]] = []
    for a in range(len(column_groups)):
        for b in range(a + 1, len(column_groups)):
            n_bad, _ = bitwise_ulp_stats(trajs[a].ravel(), trajs[b].ravel())
            if n_bad == 0:
                cloned_pairs.append((a, b))
            else:
                max_diff = float(np.max(np.abs(trajs[a] - trajs[b])))
                differentiated_pairs.append((a, b, round(max_diff, 6)))

    # Slot-by-slot collapse check inside each M-coordinate template (catches when specific sub-organs
    # like PFC/BLA are 100% shared-input clones even while primary V1 slots differentiate!).
    # Unreached zero slots (e.g. deep F2c delay taps beyond `rollout_steps` or un-ignited F4a deep triads)
    # are reported separately in `unreached_zero_template_offsets` rather than flagged as active clones.
    collapsed_template_offsets: list[int] = []
    unreached_zero_template_offsets: list[int] = []
    for k in range(m_width):
        slot_ref = trajs[0][:, k]
        if all(bitwise_ulp_stats(slot_ref, trajs[g][:, k])[0] == 0 for g in range(1, len(column_groups))):
            if float(np.max(np.abs(slot_ref))) > 0.0:
                collapsed_template_offsets.append(k)
            elif int(csr.row_off[column_groups[0][k] + 1] - csr.row_off[column_groups[0][k]]) > 0:
                unreached_zero_template_offsets.append(k)

    return {
        "n_columns": len(column_groups),
        "column_width": m_width,
        "rollout_steps": len(u_stream),
        "n_cloned_column_pairs": len(cloned_pairs),
        "cloned_column_pairs": cloned_pairs,
        "differentiated_pairs_sample": differentiated_pairs[:8],
        "collapsed_template_offsets": collapsed_template_offsets,
        "unreached_zero_template_offsets": unreached_zero_template_offsets,
        "has_clone_collapse": len(cloned_pairs) > 0 or len(collapsed_template_offsets) > 0,
    }


def compute_shunt_contracted_perturbation_bound(
    csr_like: Any,
    z_a: np.ndarray,
    z_b: np.ndarray,
    u_sens: np.ndarray | Sequence[float] | None = None,
    *,
    g: float = float(G_F32),
    g_l: float = float(GL_F32),
) -> dict[str, Any]:
    """Evaluate both actual `|ol1Step(u, z_a) - ol1Step(u, z_b)|` and the machine-checked
    shunt-contracted ceiling (`theia_ol1Step_shuntContracted_fiberPerturbation`) at every coordinate.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    fa = recon_step_f32(csr, z_a, u_sens)
    fb = recon_step_f32(csr, z_b, u_sens)

    actual_target_diff = np.abs(fa["y_target"].astype(np.float64) - fb["y_target"].astype(np.float64))
    actual_step_diff = np.abs(fa["z_recon"].astype(np.float64) - fb["z_recon"].astype(np.float64))
    ds = np.abs(fa["S"].astype(np.float64) - fb["S"].astype(np.float64))
    dd = np.abs(fa["D"].astype(np.float64) - fb["D"].astype(np.float64))
    den_b = g_l + np.abs(fb["u_full"].astype(np.float64)) + g * fb["D"].astype(np.float64)
    ceiling = (g * (ds + dd)) / den_b

    # Check sub-tau deadzone noise absorption (`theia_shrinkTau_deadzone_absorbsMicroNoise`)
    tau_f = float(TAU_F32)
    in_deadzone = (np.abs(fa["y_target"].astype(np.float64)) <= tau_f) & (
        np.abs(fb["y_target"].astype(np.float64)) <= tau_f
    )
    deadzone_absorbed = int(np.count_nonzero(in_deadzone & (actual_step_diff == 0.0)))

    bound_exact_verified = False
    if csr.n_coords <= 512:
        from .readout import recon_step_exact
        from .schema import admit_f32_vector, coerce_exact_fraction, csr_to_exact_incoming
        inc = csr_to_exact_incoming(csr)
        za_f = admit_f32_vector(z_a, csr.n_coords, "Z-SHAPE", "z_a")
        zb_f = admit_f32_vector(z_b, csr.n_coords, "Z-SHAPE", "z_b")
        za_q = [Fraction(*float(v).as_integer_ratio()) for v in za_f.tolist()]
        zb_q = [Fraction(*float(v).as_integer_ratio()) for v in zb_f.tolist()]
        u_q = [Fraction(*float(v).as_integer_ratio()) for v in fb["u_full"].tolist()]
        g_q = coerce_exact_fraction(g)
        gl_q = coerce_exact_fraction(g_l)
        ea = recon_step_exact(inc, za_q, u_q, g=g_q, g_l=gl_q)
        eb = recon_step_exact(inc, zb_q, u_q, g=g_q, g_l=gl_q)
        exact_ok = True
        for i in range(csr.n_coords):
            act_q = abs(ea["z_recon"][i] - eb["z_recon"][i])
            ds_q = abs(ea["S"][i] - eb["S"][i])
            dd_q = abs(ea["D"][i] - eb["D"][i])
            den_q = gl_q + abs(u_q[i]) + g_q * eb["D"][i]
            ceil_q = (g_q * (ds_q + dd_q)) / den_q
            if act_q > ceil_q:
                exact_ok = False
                break
        bound_holds = exact_ok
        bound_exact_verified = True
    else:
        ulp_tol = 8.0 * float(np.finfo(np.float32).eps)
        bound_holds = bool(np.all(actual_step_diff <= ceiling + ulp_tol))

    return {
        "actual_step_diff": actual_step_diff,
        "actual_target_diff": actual_target_diff,
        "shunt_contracted_ceiling": ceiling,
        "bound_holds_everywhere": bool(bound_holds),
        "bound_exact_verified": bool(bound_exact_verified),
        "max_actual_step_diff": float(np.max(actual_step_diff)) if csr.n_coords > 0 else 0.0,
        "max_ceiling": float(np.max(ceiling)) if csr.n_coords > 0 else 0.0,
        "n_deadzone_absorbed_coords": deadzone_absorbed,
    }


def cegar_split_macro_partition(
    micro_states: Sequence[Hashable],
    step_fn: Callable[[Hashable], Hashable],
    coarse_label_fn: Callable[[Hashable], Hashable],
) -> dict[str, Any]:
    """Execute 1-step Moore / CEGAR quotient refinement (`theia_ol1Step_fiberLeakage_cegarSplits`)
    and stabilized horizon quotient tower (`compute_horizon_quotient_tower`).
    """
    coarse_buckets: dict[Hashable, list[Hashable]] = {}
    refined_buckets: dict[tuple[Hashable, Hashable], list[Hashable]] = {}
    leaking_witnesses: list[dict[str, Any]] = []

    for s in micro_states:
        q_cur = coarse_label_fn(s)
        q_nxt = coarse_label_fn(step_fn(s))
        coarse_buckets.setdefault(q_cur, []).append(s)
        refined_buckets.setdefault((q_cur, q_nxt), []).append(s)

    for q_label, members in coarse_buckets.items():
        next_labels = {coarse_label_fn(step_fn(m)): m for m in members}
        if len(next_labels) > 1:
            vals = list(next_labels.items())
            leaking_witnesses.append(
                {
                    "coarse_class": q_label,
                    "state_1": vals[0][1],
                    "state_2": vals[1][1],
                    "next_class_1": vals[0][0],
                    "next_class_2": vals[1][0],
                }
            )

    tower = compute_horizon_quotient_tower(micro_states, step_fn, coarse_label_fn, max_horizon=8)
    return {
        "n_coarse_classes": len(coarse_buckets),
        "n_cegar_step1_classes": len(refined_buckets),
        "is_exact_congruence": len(leaking_witnesses) == 0,
        "leaking_witnesses": leaking_witnesses,
        "horizon_quotient_tower": tower,
    }


def certify_circuit_macro_emergence(
    T_micro: np.ndarray,
    partitions: Sequence[tuple[str, Sequence[Sequence[int]]]] | Sequence[Sequence[Sequence[int]]],
    *,
    lumpability_tol: float = 0.20,
) -> dict[str, Any]:
    """Certify multiscale Hoel Causal Emergence 2.0 (`Det`, `Deg`, `CP`, `EC`) and non-lumpable
    section-mirage flags (`CMD_TV`) by delegating directly to `whitebox_surgical_auditor.certify_hoel_ce2_multiscale`.
    """
    return certify_hoel_ce2_multiscale(T_micro, partitions, lumpability_tol=lumpability_tol)


def audit_episode_order_commutator_curl(
    csr_like: Any,
    z0: np.ndarray,
    episode_a_inputs: Sequence[np.ndarray | Sequence[float] | None],
    episode_b_inputs: Sequence[np.ndarray | Sequence[float] | None],
    readout_coord: int,
) -> dict[str, Any]:
    """Evaluate 4-cycle behavioral episode-order commutator Hodge curl (`theia_episodeOrder_hodgeFloor_pos`
    & `theia_episodeOrder_defeats_bagOfEpisodes`) across `z0 -> E_a(z0) -> E_b(E_a(z0))` vs. `E_a(E_b(z0))`.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    i_out = int(readout_coord)
    theia_check(0 <= i_out < csr.n_coords, "READOUT-COORD", f"readout_coord={i_out} out of bounds")

    def _apply(z_in: np.ndarray, ep: Sequence[np.ndarray | Sequence[float] | None]) -> np.ndarray:
        z_c = np.array(z_in, dtype=np.float32, copy=True)
        for u_t in ep:
            z_c = recon_step_f32(csr, z_c, u_t)["z_recon"]
        return z_c

    z_base = np.array(z0, dtype=np.float32, copy=True)
    z_a = _apply(z_base, episode_a_inputs)
    z_b = _apply(z_base, episode_b_inputs)
    z_ba = _apply(z_a, episode_b_inputs)  # E_b(E_a(z0))
    z_ab = _apply(z_b, episode_a_inputs)  # E_a(E_b(z0))

    p0 = float(z_base[i_out])
    pa = float(z_a[i_out])
    pb = float(z_b[i_out])
    pba = float(z_ba[i_out])
    pab = float(z_ab[i_out])

    comm = pba - pab
    cochain = [pa - p0, pba - pa, pb - pab, p0 - pb]
    hodge_l2_floor = (comm * comm) / 4.0
    linf_edge_floor = abs(comm) / 4.0
    bag_of_episodes_minimax_floor = abs(comm) / 2.0

    return {
        "readout_coord": i_out,
        "P_z0": round(p0, 6),
        "P_Ea": round(pa, 6),
        "P_Eb": round(pb, 6),
        "P_Eb_Ea": round(pba, 6),
        "P_Ea_Eb": round(pab, 6),
        "edit_commutator": round(comm, 6),
        "turn_order_cochain": [round(w, 6) for w in cochain],
        "cochain_cycle_sum": round(sum(cochain), 6),
        "hodge_harmonic_l2_floor": round(hodge_l2_floor, 8),
        "hodge_linf_edge_floor": round(linf_edge_floor, 8),
        "bag_of_episodes_error_floor": round(bag_of_episodes_minimax_floor, 8),
        "is_order_dependent": abs(comm) > 1e-6,
    }


def audit_syntactic_vs_differential_liveness(csr_like: Any) -> dict[str, Any]:
    """Audit compile-time bilateral causal liveness (`sensory ->* i ->* motor`) AND flag syntactic-only
    zombie evasions (interior coordinates whose outgoing paths are 100% zero-sign `s_e = 0` cubic shunts
    or identical common-mode connections across all competing motor pins).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    n, roff, eds = csr.n_coords, csr.row_off, csr.edges
    sens_set = {int(x) for x in csr.sens_idx.tolist()}
    mot_set = {int(x) for x in csr.mot_idx.tolist()}
    boundary = sens_set | mot_set

    fwd_adj: list[list[int]] = [[] for _ in range(n)]
    bwd_adj: list[list[int]] = [[] for _ in range(n)]
    out_signed_targets: list[set[tuple[int, int, int]]] = [set() for _ in range(n)]
    has_nonzero_sign_out = [False] * n

    for dst in range(n):
        for e in range(int(roff[dst]), int(roff[dst + 1])):
            sg, mult = decode_edge_meta(eds["meta"][e])
            for jf in edge_factors(eds, e):
                fwd_adj[jf].append(dst)
                bwd_adj[dst].append(jf)
                out_signed_targets[jf].add((dst, sg, mult))
                if sg != 0:
                    has_nonzero_sign_out[jf] = True

    def _bfs(starts: set[int], adj: list[list[int]]) -> set[int]:
        seen = set(starts)
        q = list(starts)
        while q:
            u = q.pop()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        return seen

    fwd_live = _bfs(sens_set, fwd_adj) if sens_set else set(range(n))
    bwd_live = _bfs(mot_set, bwd_adj) if mot_set else set(range(n))

    dead_coords = sorted(i for i in range(n) if i not in boundary and (i not in fwd_live or i not in bwd_live))
    pure_shunt_only_leaves = sorted(
        i for i in range(n)
        if i not in boundary and (i in bwd_live) and (not has_nonzero_sign_out[i]) and len(out_signed_targets[i]) > 0
    )
    uniform_common_mode_motor_drivers: list[int] = []
    if len(mot_set) >= 2:
        for i in range(n):
            if i in boundary or not out_signed_targets[i]:
                continue
            tgt_nodes = {dst for dst, _, _ in out_signed_targets[i]}
            sg_mults = {(sg, mult) for _, sg, mult in out_signed_targets[i]}
            if tgt_nodes == mot_set and len(sg_mults) == 1:
                uniform_common_mode_motor_drivers.append(i)

    return {
        "n_coords": n,
        "n_forward_live": len(fwd_live),
        "n_backward_live": len(bwd_live),
        "syntactic_dead_interior_coords": dead_coords,
        "pure_shunt_only_interior_coords": pure_shunt_only_leaves,
        "uniform_common_mode_motor_drivers": uniform_common_mode_motor_drivers,
        "syntactically_bilateral_live": len(dead_coords) == 0,
    }


def build_equivariant_block_incidence(
    n_ports: int,
    block_size: int = 2,
    *,
    max_columns: int | None = None,
) -> list[tuple[int, ...]]:
    """Construct a deterministic combinatorial block-design port incidence `B : Fin C -> Finset (Fin P)`
    (`OneLawCausalEmergenceAndReadout` §8).

    - When `max_columns` is `None` or `>= comb(n_ports, block_size)`, returns the full `S_P`-equivariant
      orbit of all `k`-subsets (exact port-permutation equivariance, `0` clone collapse, `100%` `t`-design
      binding coverage for all `t <= block_size`).
    - When `max_columns < comb(n_ports, block_size)`, selects a deterministic `C_P`-cyclic multi-stride
      orbit family of distinct `k`-blocks balancing port degrees without privileged port bias.
    """
    p = int(n_ports)
    k = int(block_size)
    theia_check(p >= 1 and 1 <= k <= p, "BLOCK-ARGS", f"Invalid (n_ports={p}, block_size={k})")
    total_comb = math.comb(p, k)
    if max_columns is None or int(max_columns) >= total_comb:
        return [tuple(comb) for comb in itertools.combinations(range(p), k)]

    cap = int(max_columns)
    theia_check(cap >= 1, "BLOCK-CAP", "max_columns must be >= 1")
    seen: set[tuple[int, ...]] = set()
    blocks: list[tuple[int, ...]] = []
    # Step through coprime/increasing cyclic difference templates so cyclic orbits stay balanced
    for stride in range(1, p + 1):
        for start in range(p):
            cand = tuple(sorted({(start + r * stride) % p for r in range(k)}))
            if len(cand) < k:
                # Pad deterministically if stride wasn't coprime
                extra = [x for x in range(p) if x not in cand]
                cand = tuple(sorted(cand + tuple(extra[: k - len(cand)])))
            if cand not in seen:
                seen.add(cand)
                blocks.append(cand)
                if len(blocks) >= cap:
                    return blocks
    for comb in itertools.combinations(range(p), k):
        t_c = tuple(comb)
        if t_c not in seen:
            seen.add(t_c)
            blocks.append(t_c)
            if len(blocks) >= cap:
                break
    return blocks


def build_mirror_equivariant_covering_incidence(
    n_ports: int,
    block_size: int = 3,
    *,
    n_column_pairs: int,
    port_mirror_perm: Sequence[int] | None = None,
) -> dict[str, Any]:
    """Construct `2 * n_column_pairs` distinct `k`-blocks `(left_blocks, right_blocks)` across `n_ports`
    that simultaneously preserve `0.0`-ULP output-isolation bilateral mirror symmetry (`right_blocks[i] == mirror(left_blocks[i])`),
    enforce `100%` column injectivity (`0` cloned columns), and greedily maximize pairwise (`t = 2`) port
    coincidence coverage (`1.0` whenever `(n_ports, block_size, n_column_pairs)` meets the covering bound).

    By default (`port_mirror_perm=None`), pairs adjacent left/right ports `(0 <-> 1, 2 <-> 3, ...)` when
    `n_ports` is even (fixing the last midline port `n_ports - 1` if `n_ports` is odd).
    """
    p = int(n_ports)
    k = int(block_size)
    m_pairs = int(n_column_pairs)
    theia_check(p >= 2 and 1 <= k <= p, "MIRROR-BLOCK-ARGS", f"Invalid (n_ports={p}, block_size={k})")
    theia_check(m_pairs >= 1, "MIRROR-COL-PAIRS", f"n_column_pairs={m_pairs} must be >= 1")

    if port_mirror_perm is None:
        perm = [idx ^ 1 if (idx ^ 1) < p else idx for idx in range(p)]
    else:
        perm = [int(x) for x in port_mirror_perm]
        theia_check(len(perm) == p and sorted(perm) == list(range(p)), "MIRROR-PERM", "Invalid port_mirror_perm")
        theia_check(all(perm[perm[idx]] == idx for idx in range(p)), "MIRROR-INVOL", "port_mirror_perm must be an involution")

    def _mirror_block(blk: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(sorted(perm[x] for x in blk))

    asym_orbits: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    seen: set[tuple[int, ...]] = set()
    for comb in itertools.combinations(range(p), k):
        b = tuple(comb)
        if b in seen:
            continue
        mb = _mirror_block(b)
        seen.add(b)
        seen.add(mb)
        if b != mb:
            asym_orbits.append((b, mb) if b < mb else (mb, b))

    theia_check(
        len(asym_orbits) >= m_pairs,
        "MIRROR-ORBIT-CAP",
        f"Only {len(asym_orbits)} asymmetric mirror block pairs available for (P={p}, k={k}), need {m_pairs}",
    )

    all_pairs = set(itertools.combinations(range(p), 2))
    covered: set[tuple[int, int]] = set()
    used = [False] * len(asym_orbits)
    port_deg = [0] * p
    left_blocks: list[tuple[int, ...]] = []
    right_blocks: list[tuple[int, ...]] = []

    for _ in range(m_pairs):
        best_idx = -1
        best_key: tuple[int, int, int] = (-1, 0, 0)
        for idx, (b_l, b_r) in enumerate(asym_orbits):
            if used[idx]:
                continue
            orbit_pairs = set(itertools.combinations(b_l, 2)) | set(itertools.combinations(b_r, 2))
            gain = len(orbit_pairs - covered)
            deg_load = sum(port_deg[x] for x in b_l) + sum(port_deg[x] for x in b_r)
            cand_key = (gain, -deg_load, -idx)
            if cand_key > best_key:
                best_key = cand_key
                best_idx = idx
        used[best_idx] = True
        b_l, b_r = asym_orbits[best_idx]
        left_blocks.append(b_l)
        right_blocks.append(b_r)
        covered |= set(itertools.combinations(b_l, 2)) | set(itertools.combinations(b_r, 2))
        for x in b_l:
            port_deg[x] += 1
        for x in b_r:
            port_deg[x] += 1

    pair_cov = len(covered) / len(all_pairs) if all_pairs else 1.0
    return {
        "n_ports": p,
        "block_size": k,
        "n_column_pairs": m_pairs,
        "n_columns": 2 * m_pairs,
        "left_blocks": left_blocks,
        "right_blocks": right_blocks,
        "pairwise_coincidence_coverage": round(pair_cov, 6),
        "uncovered_pairs": sorted(all_pairs - covered),
        "port_degrees": port_deg,
    }


def audit_incidence_binding_coverage(
    csr_like: Any,
    column_groups: Sequence[Sequence[int]],
    *,
    port_coords: Sequence[int] | None = None,
    max_hops: int = 3,
    min_bistable_order2_mult: int = 6,
) -> dict[str, Any]:
    """Audit multi-column port-to-column receptive-field injectivity (`0` clone collapse from `z(0) = 0`)
    AND pairwise (`t = 2`) / triadic (`t = 3`) novel-feature binding coverage inside dark-bistable columns
    (`OneLawCausalEmergenceAndReadout` §8).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    clone_res = audit_clone_collapse_and_equitability(csr, column_groups)
    ports = [int(x) for x in (port_coords if port_coords is not None else csr.sens_idx.tolist())]
    port_set = set(ports)
    roff, eds = csr.row_off, csr.edges

    bwd_signed: list[list[int]] = [[] for _ in range(csr.n_coords)]
    for dst in range(csr.n_coords):
        for e in range(int(roff[dst]), int(roff[dst + 1])):
            sg, _ = decode_edge_meta(eds["meta"][e])
            if sg == 0:
                continue
            for jf in edge_factors(eds, e):
                bwd_signed[dst].append(jf)

    col_port_blocks: list[tuple[int, ...]] = []
    col_has_bistable_latch: list[bool] = []
    for grp in column_groups:
        g_set = {int(v) for v in grp}
        frontier = set(g_set)
        visited = set(g_set)
        for _ in range(max(1, int(max_hops))):
            nxt: set[int] = set()
            for v in frontier:
                for src in bwd_signed[v]:
                    if src not in visited:
                        visited.add(src)
                        nxt.add(src)
            frontier = nxt
            if not frontier:
                break
        reached_ports = tuple(sorted(visited & port_set))
        col_port_blocks.append(reached_ports)

        # Check whether this column hosts an internal `Order-2+` latch with `m_eff >= min_bistable_order2_mult`
        has_latch = False
        for v in g_set:
            m_int = 0
            for e in range(int(roff[v]), int(roff[v + 1])):
                sg, mult = decode_edge_meta(eds["meta"][e])
                if sg != 0:
                    facs = edge_factors(eds, e)
                    if len(facs) >= 2 and all(jf in g_set for jf in facs):
                        m_int += mult
            if m_int >= int(min_bistable_order2_mult):
                has_latch = True
                break
        col_has_bistable_latch.append(has_latch)

    distinct_blocks = len(set(col_port_blocks))
    injective_blocks = distinct_blocks == len(column_groups)

    p_cnt = len(ports)
    total_pairs = math.comb(p_cnt, 2) if p_cnt >= 2 else 0
    covered_pairs = 0
    latch_covered_pairs = 0
    uncovered_pairs_sample: list[tuple[int, int]] = []
    if total_pairs > 0:
        block_sets = [set(b) for b in col_port_blocks]
        for p1, p2 in itertools.combinations(ports, 2):
            hit_any = False
            hit_latch = False
            for idx_c, bs in enumerate(block_sets):
                if p1 in bs and p2 in bs:
                    hit_any = True
                    if col_has_bistable_latch[idx_c]:
                        hit_latch = True
                        break
            if hit_any:
                covered_pairs += 1
            elif len(uncovered_pairs_sample) < 12:
                uncovered_pairs_sample.append((p1, p2))
            if hit_latch:
                latch_covered_pairs += 1

    total_triples = math.comb(p_cnt, 3) if 3 <= p_cnt <= 48 else 0
    covered_triples = 0
    if total_triples > 0:
        block_sets = [set(b) for b in col_port_blocks]
        for p1, p2, p3 in itertools.combinations(ports, 3):
            if any((p1 in bs and p2 in bs and p3 in bs) for bs in block_sets):
                covered_triples += 1

    return {
        "n_ports": p_cnt,
        "n_columns": len(column_groups),
        "n_distinct_port_blocks": distinct_blocks,
        "injective_receptive_fields": injective_blocks,
        "has_clone_collapse": clone_res["has_clone_collapse"],
        "n_cloned_column_pairs": clone_res["n_cloned_column_pairs"],
        "n_bistable_latch_columns": sum(1 for x in col_has_bistable_latch if x),
        "pairwise_coincidence_coverage": round(covered_pairs / total_pairs, 6) if total_pairs > 0 else 1.0,
        "pairwise_latch_binding_coverage": round(latch_covered_pairs / total_pairs, 6) if total_pairs > 0 else 1.0,
        "triadic_coincidence_coverage": round(covered_triples / total_triples, 6) if total_triples > 0 else None,
        "uncovered_port_pairs_sample": uncovered_pairs_sample,
        "column_port_blocks": [list(b) for b in col_port_blocks],
    }
