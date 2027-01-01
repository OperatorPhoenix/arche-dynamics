"""arche_dynamics.lifters -- Pure `[0, 1)^N` Non-Negative Hypergraph Assembler & Certified Structural Lifters.

Domain-blind non-negative hypergraph construction (`mult <= 8`, `deg_in <= 64`, `k in 1..3`) and
certified lifting primitives backed by `AtlasTheory`:
  - `NonNegativeChartAssembler` / `NonNegativeAssembler`: index-blind sheet allocation, canonical
    hyperedge coalescing, conservative carrier forks, opponent difference chutes, disruption squares,
    subcritical elastic warmth cascades, coupled surface/deep routing latches, and conserved cliques.
  - 8 certified structural lifters:
      1. `phase_ring(phases, erase_mode="self_decay" | "opponent_shunt")`
      2. `dual_rail_signed_pair(n_logical, shunt_mult=4)` + `encode_signed` / `decode_signed`
      3. `simplex_reservoir(rate, fast_rate=None, coupling_mult=4)` (`Physics` plan)
      4. `delay_ladder(stages)`
      5. `quorum_tree(inputs, restore_gain=True)` + `quorum_tree_latency` (gain-restored for arbitrary `K`!)
      6. `sheaf_lag_fiber(n_channels, lag_depths)`
      7. `weber_ratiometric_gauge(value, reference)` + `ratiometric_drive`
      8. `impedance_adapter_diode(mode="capability_token" | "spence_escrow", quorum_k=3)` + `capability_diode`
  - 2 exact charge-balanced dynamical network builders:
      9. `build_energy_arousal_gate` (`O_E` global / `O_L` local non-inverting energy arousal + inhibitory twin)
     10. `build_curvature_revision_network` (`O_P` plaquette / `O_G` arousal-gated silent curvature revision)

Zero bare `assert` statements (`-B -O`-safe; fails closed via `theia_check` / `TheiaRefusal`).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import itertools
from operator import index
from typing import Any, Literal, Sequence

import numpy as np

from .physics import Physics
from .schema import (
    TheiaCircuit,
    build_csr_from_incoming,
    coerce_exact_fraction,
    theia_check,
)

MAX_DEG_IN: int = 64
MAX_TUPLE_MULT: int = 8
CLIQUE_REVERSAL_SHUNT_DENOM_THRESHOLD: float = 6.0 / 11.0
DEFAULT_CONSERVED_CLIQUE_SHUNT_MULT: int = 3


def _require_prim(cond: bool, code: str, msg: str) -> None:
    theia_check(cond, f"CONE_PRIM_{code}", msg)


def _size(value: int, minimum: int) -> int:
    _require_prim(
        isinstance(value, (int, np.integer)) and not isinstance(value, bool) and value >= minimum,
        "SIZE",
        f"expected an integer >= {minimum}",
    )
    return index(value)


def _build_mirror_covering_blocks(
    n_inputs: int,
    *,
    block_size: int = 3,
    n_column_pairs: int = 1,
) -> dict[str, Any]:
    """Local wrapper avoiding circular import with `quotient` while reusing its exact incidence law."""
    from .quotient import build_mirror_equivariant_covering_incidence

    return build_mirror_equivariant_covering_incidence(
        n_inputs,
        block_size=block_size,
        n_column_pairs=n_column_pairs,
    )


# =============================================================================
# 1. Pure-Integer `[0, 1)^N` Non-Negative Hypergraph Assembler
# =============================================================================


@dataclass(frozen=True)
class ChartSheet:
    """Indexed population of coordinates carrying bilateral LR mirror symmetry `lr_perm`."""

    name: str
    tier: str
    chart: str
    role: str
    coords: tuple[int, ...]
    lr_perm: tuple[int, ...]
    dormant_at_birth: bool = False


class NonNegativeChartAssembler:
    """Pure-integer `[0, 1)^N` hypergraph assembler enforcing fan-in/weight cap caps at compile time."""

    def __init__(self, name: str) -> None:
        self.name = str(name)
        self.incoming: list[list[tuple[int, int, tuple[int, ...]]]] = []
        self.coord_names: list[str] = []
        self.coord_charts: list[str] = []
        self.coord_blocks: list[str] = []
        self.sens_idx: list[int] = []
        self.mot_idx: list[int] = []
        self.tier_counts: dict[str, int] = {}
        self.chart_counts: dict[str, int] = {}
        self.dormant_coords: set[int] = set()
        self.structural_latch_coords: list[int] = []
        self.frontier_latch_coords: list[int] = []
        self.proto_nucleation_coords: list[int] = []
        self._conc_chunk_cache: dict[tuple[bool, tuple[int, ...]], int] = {}

    @property
    def n_coords(self) -> int:
        return len(self.incoming)

    def alloc_sheet(
        self,
        name: str,
        count: int,
        lr_perm: Sequence[int],
        *,
        tier: str,
        chart: str,
        block: str = "W2",
        role: str = "",
        sensory: bool = False,
        motor: bool = False,
        dormant_at_birth: bool = False,
    ) -> ChartSheet:
        _require_prim(count >= 1 and len(lr_perm) == count, "SHEET-PERM", f"Bad lr_perm on {name}")
        base = len(self.incoming)
        coords = tuple(range(base, base + count))
        for k in range(count):
            cid = base + k
            self.incoming.append([])
            self.coord_names.append(f"{name}[{k}]")
            self.coord_charts.append(chart)
            self.coord_blocks.append(block)
            if sensory:
                self.sens_idx.append(cid)
            if motor:
                self.mot_idx.append(cid)
            if dormant_at_birth:
                self.dormant_coords.add(cid)
        self.tier_counts[tier] = self.tier_counts.get(tier, 0) + count
        self.chart_counts[chart] = self.chart_counts.get(chart, 0) + count
        return ChartSheet(
            name=name,
            tier=tier,
            chart=chart,
            role=role,
            coords=coords,
            lr_perm=tuple(int(p) for p in lr_perm),
            dormant_at_birth=dormant_at_birth,
        )

    def add_term(self, dst: int, sign_s: int, mult: int, factors: Sequence[int]) -> None:
        """Add or coalesce an integer hyperedge `(sign_s in {-1, 0, +1}, 1 <= mult <= 8, 1 <= k <= 3)`."""
        _require_prim(sign_s in (-1, 0, 1), "BAD-SIGN", f"Invalid sign_s={sign_s}")
        _require_prim(1 <= len(factors) <= 3, "BAD-ORDER", f"Invalid arity {len(factors)}")
        m_add = int(mult)
        if m_add <= 0:
            return
        fac = tuple(sorted(int(j) for j in factors))
        row = self.incoming[int(dst)]

        tot_canon = sum(ex_m for (_ex_s, ex_m, ex_f) in row if ex_f == fac)
        for idx, (ex_s, ex_m, ex_f) in enumerate(row):
            if ex_f == fac and ex_s == sign_s:
                budget = MAX_TUPLE_MULT - (tot_canon - ex_m)
                new_m = min(budget, ex_m + m_add)
                if new_m > 0:
                    row[idx] = (sign_s, new_m, fac)
                return

        rem_budget = MAX_TUPLE_MULT - tot_canon
        if rem_budget <= 0 or len(row) >= MAX_DEG_IN:
            return
        row.append((sign_s, min(rem_budget, m_add), fac))

    def add_terms(self, dst: int, specs: Sequence[tuple[int, int, Sequence[int]]]) -> None:
        for sg, m, fac in specs:
            self.add_term(dst, sg, m, fac)

    def add_conserved_term(
        self,
        src_coord: int,
        dst_coord: int,
        sign_s: int,
        mult: int,
        *,
        back_mult: int = 1,
        extra_factors: Sequence[int] = (),
    ) -> None:
        """Add an energy-conserved hyperedge paired with a reciprocal pure-denominator drain on `src_coord`."""
        s_c = int(src_coord)
        d_c = int(dst_coord)
        _require_prim(0 <= s_c < self.n_coords, "CONSERVED-SRC", f"src_coord={s_c} out of [0, {self.n_coords})")
        _require_prim(0 <= d_c < self.n_coords, "CONSERVED-DST", f"dst_coord={d_c} out of [0, {self.n_coords})")
        factors = (s_c, *(int(f) for f in extra_factors))
        _require_prim(1 <= len(factors) <= 3, "CONSERVED-ARITY", f"Conserved arity {len(factors)} not in 1..3")
        for f_c in factors:
            _require_prim(0 <= f_c < self.n_coords, "CONSERVED-FAC", f"factor={f_c} out of [0, {self.n_coords})")
        m_fwd = int(mult)
        if m_fwd <= 0:
            return
        self.add_term(d_c, int(sign_s), m_fwd, factors)
        m_back = int(back_mult)
        if m_back > 0 and s_c != d_c:
            self.add_term(s_c, 0, min(MAX_TUPLE_MULT, m_back), (d_c,))

    def add_carrier_fork(
        self,
        src_coord: int,
        latch_coord: int,
        *,
        default_dst: int | None = None,
        deflected_dst: int | None = None,
        mult: int = 6,
        shunt_mult: int = 4,
    ) -> None:
        """Stamp conservative deflection fork `default <- m * src * (1 - latch)`, `deflected <- m * src * latch`."""
        if default_dst is not None:
            self.add_term(default_dst, +1, mult, (src_coord,))
            self.add_term(default_dst, -1, mult, (src_coord, latch_coord))
            if shunt_mult > 0:
                self.add_term(default_dst, 0, shunt_mult, (latch_coord,))
        if deflected_dst is not None:
            self.add_term(deflected_dst, +1, mult, (src_coord, latch_coord))

    def add_opponent_pair(
        self,
        a_coord: int,
        b_coord: int,
        a_gt_b_dst: int,
        b_gt_a_dst: int,
        *,
        mult: int = 6,
        shunt_mult: int = 4,
    ) -> None:
        """Stamp dual `[0, 1)^N` half-wave opponent chutes (`m a(1 - b)` and `m b(1 - a)`)."""
        self.add_carrier_fork(
            a_coord, b_coord, default_dst=a_gt_b_dst, deflected_dst=None, mult=mult, shunt_mult=shunt_mult
        )
        self.add_carrier_fork(
            b_coord, a_coord, default_dst=b_gt_a_dst, deflected_dst=None, mult=mult, shunt_mult=shunt_mult
        )

    def add_disruption_square(
        self,
        live_coord: int,
        base_coord: int,
        dst_coord: int,
        *,
        mult: int = 4,
    ) -> None:
        """Stamp non-negative equilibrium-disruption square `m(x - x_bar)^2` (`1 <= m <= 4` so `2*m <= 8`)."""
        m = min(4, max(1, int(mult)))
        self.add_term(dst_coord, +1, m, (live_coord, live_coord))
        self.add_term(dst_coord, -1, 2 * m, (live_coord, base_coord))
        self.add_term(dst_coord, +1, m, (base_coord, base_coord))

    def connect_mirror_covering(
        self,
        src: ChartSheet,
        dst: ChartSheet,
        *,
        block_size: int = 3,
        mult: int = 3,
        gate_sheet: ChartSheet | None = None,
    ) -> None:
        """Wire injective bilateral-mirror covering blocks (`0.0%` clones, `100%` pair coverage)."""
        left_dst = [i for i in range(len(dst.coords)) if i < dst.lr_perm[i]]
        self_dst = [i for i in range(len(dst.coords)) if i == dst.lr_perm[i]]
        src_pairs: list[int] = []
        seen_s: set[int] = set()
        for i, j in enumerate(src.lr_perm):
            if i not in seen_s and i != j:
                src_pairs.extend([i, j])
                seen_s.update([i, j])
        if not src_pairs:
            src_pairs = list(range(len(src.coords)))

        mc = _build_mirror_covering_blocks(
            len(src_pairs),
            block_size=min(block_size, len(src_pairs)),
            n_column_pairs=max(1, len(left_dst)),
        )
        for pair_k, d_l in enumerate(left_dst):
            d_r = dst.lr_perm[d_l]
            b_l = mc["left_blocks"][pair_k]
            b_r = tuple(x ^ 1 for x in b_l)
            for pos in range(len(b_l)):
                s_l = src.coords[src_pairs[b_l[pos]]]
                s_r = src.coords[src_pairs[b_r[pos]]]
                if gate_sheet is not None:
                    self.add_term(dst.coords[d_l], +1, mult, (s_l, gate_sheet.coords[d_l]))
                    self.add_term(dst.coords[d_r], +1, mult, (s_r, gate_sheet.coords[d_r]))
                else:
                    self.add_term(dst.coords[d_l], +1, mult, (s_l,))
                    self.add_term(dst.coords[d_r], +1, mult, (s_r,))

        for idx_s, d_m in enumerate(self_dst):
            pa = src_pairs[(2 * idx_s) % len(src_pairs)]
            pb = src.lr_perm[pa]
            if gate_sheet is not None:
                self.add_term(dst.coords[d_m], +1, mult, (src.coords[pa], gate_sheet.coords[d_m]))
                self.add_term(dst.coords[d_m], +1, mult, (src.coords[pb], gate_sheet.coords[d_m]))
            else:
                self.add_term(dst.coords[d_m], +1, mult, (src.coords[pa],))
                self.add_term(dst.coords[d_m], +1, mult, (src.coords[pb],))

    def connect_divisive_lateral(
        self,
        sheet: ChartSheet,
        peer_groups: Sequence[Sequence[int]],
        *,
        mult: int = 3,
        order: int = 1,
    ) -> None:
        for idx, peers in enumerate(peer_groups):
            for p_i in peers:
                if p_i != idx:
                    self.add_term(sheet.coords[idx], 0, mult, (sheet.coords[p_i],) * order)

    def pool_concentrator_sheet(
        self,
        groups: Sequence[Sequence[int]],
        lr_perm: Sequence[int],
        *,
        name: str,
        tier: str,
        chart: str,
        block: str = "W2",
        fanin: int = 8,
        dormant_at_birth: bool = False,
    ) -> ChartSheet:
        """Reduce arbitrary-width non-negative coordinate groups via uniform-arity concentrator trees."""
        out = self.alloc_sheet(
            name,
            len(groups),
            lr_perm,
            tier=tier,
            chart=chart,
            block=block,
            role="concentrator",
            dormant_at_birth=dormant_at_birth,
        )
        for g_idx, (grp, dst_c) in enumerate(zip(groups, out.coords)):
            cur = [int(c) for c in grp]
            _require_prim(len(cur) >= 1, "EMPTY-POOL", f"Empty pool group {g_idx} on {name}")
            lvl = 0
            while len(cur) > fanin:
                chunks = [cur[i : i + fanin] for i in range(0, len(cur), fanin)]
                next_cur: list[int] = []
                for c_idx, ch_k in enumerate(chunks):
                    ckey = (bool(dormant_at_birth), tuple(sorted(int(x) for x in ch_k)))
                    cached_c = self._conc_chunk_cache.get(ckey)
                    if cached_c is not None:
                        next_cur.append(cached_c)
                    else:
                        mid = self.alloc_sheet(
                            f"{name}_g{g_idx}_l{lvl}_c{c_idx}",
                            1,
                            (0,),
                            tier=tier,
                            chart=chart,
                            block=block,
                            role="concentrator_mid",
                            dormant_at_birth=dormant_at_birth,
                        )
                        m_c = mid.coords[0]
                        for s_c in ch_k:
                            self.add_term(m_c, +1, 4, (s_c,))
                        self._conc_chunk_cache[ckey] = m_c
                        next_cur.append(m_c)
                cur = next_cur
                lvl += 1
            for s_c in cur:
                self.add_term(dst_c, +1, 4, (s_c,))
        return out

    def stamp_elastic_warmth_sheet(
        self,
        driver: ChartSheet,
        *,
        name: str,
        stages: int = 2,
        m_hold: int = 2,
        gate: ChartSheet | None = None,
        block: str = "W2",
    ) -> ChartSheet:
        """Stamp `stages`-hop subcritical `[0, 1)^N` elastic warmth cascade."""
        n_c = len(driver.coords)
        is_dorm = driver.dormant_at_birth or (gate is not None)
        m_hi = min(2, max(1, int(m_hold)))
        m_lo = 1
        prev_a: ChartSheet | None = None
        for st in range(max(1, int(stages))):
            wa = self.alloc_sheet(
                f"{name}_s{st}a",
                n_c,
                driver.lr_perm,
                tier=driver.tier,
                chart=driver.chart,
                block=block,
                role="elastic_warmth",
                dormant_at_birth=is_dorm,
            )
            wb = self.alloc_sheet(
                f"{name}_s{st}b",
                n_c,
                driver.lr_perm,
                tier=driver.tier,
                chart=driver.chart,
                block=block,
                role="elastic_warmth",
                dormant_at_birth=is_dorm,
            )
            for idx in range(n_c):
                a_c, b_c = wa.coords[idx], wb.coords[idx]
                if st == 0:
                    drv_c = driver.coords[idx]
                    if gate is not None:
                        g_c = gate.coords[idx]
                        self.add_term(a_c, +1, 7, (drv_c, drv_c, g_c))
                        self.add_term(b_c, +1, 6, (drv_c, drv_c, g_c))
                    else:
                        self.add_term(a_c, +1, 7, (drv_c, drv_c))
                        self.add_term(b_c, +1, 6, (drv_c, drv_c))
                else:
                    prev_coord = prev_a.coords[idx] if prev_a is not None else driver.coords[idx]
                    self.add_term(a_c, +1, 7, (prev_coord, prev_coord))
                    self.add_term(b_c, +1, 6, (prev_coord, prev_coord))
                self.add_term(a_c, +1, m_hi, (b_c, b_c))
                self.add_term(b_c, +1, m_lo, (a_c, a_c))
            prev_a = wa
        _require_prim(prev_a is not None, "WARMTH-NONE", "No warmth stages stamped")
        return prev_a  # type: ignore[return-value]

    def stamp_conserved_memory_clique(
        self,
        commit_coords: int | Sequence[int],
        *,
        sal_go: int | Sequence[int | None],
        sal_av: int | Sequence[int | None] | None = None,
        warm_coords: int | Sequence[int] | None = None,
        name: str = "conserved_clique",
        lr_perm: Sequence[int] | None = None,
        tier: str = "T2",
        chart: str = "C2",
        block: str = "W2",
        clique_shunt_mult: int = DEFAULT_CONSERVED_CLIQUE_SHUNT_MULT,
        credit_mult: int = 8,
        include_av: bool = True,
        cross_action_shunt: bool = True,
        dormant_at_birth: bool = False,
    ) -> dict[str, Any]:
        """Stamp single-node `m = 8` non-bipartite memory pegs sharing a `D^0 > 6/11` mutual clique."""
        c_list = [int(commit_coords)] if isinstance(commit_coords, int) else [int(c) for c in commit_coords]
        n_act = len(c_list)
        _require_prim(n_act >= 1, "CLIQUE-EMPTY", "commit_coords must contain at least 1 coordinate")
        c_shunt = int(clique_shunt_mult)
        _require_prim(2 <= c_shunt <= MAX_TUPLE_MULT, "CLIQUE-SHUNT-MULT", f"clique_shunt_mult={c_shunt} out of 2..8")
        m_cred = int(credit_mult)
        _require_prim(1 <= m_cred <= MAX_TUPLE_MULT, "CLIQUE-CREDIT-MULT", f"Invalid credit_mult={m_cred}")

        if warm_coords is None:
            w_list = list(c_list)
        elif isinstance(warm_coords, int):
            w_list = [int(warm_coords)] * n_act
        else:
            w_list = [int(w) for w in warm_coords]
            _require_prim(len(w_list) == n_act, "CLIQUE-WARM-LEN", f"len(warm_coords)={len(w_list)} != {n_act}")

        def _expand_sal(sal_arg: int | Sequence[int | None] | None, tag: str) -> list[int | None]:
            if sal_arg is None:
                return [None] * n_act
            if isinstance(sal_arg, int):
                return [int(sal_arg)] * n_act
            seq = [None if x is None else int(x) for x in sal_arg]
            _require_prim(len(seq) == n_act, f"CLIQUE-{tag}-LEN", f"len({tag})={len(seq)} != {n_act}")
            return seq

        sal_go_list = _expand_sal(sal_go, "SAL-GO")
        eff_include_av = bool(include_av) and (sal_av is not None)
        sal_av_list = _expand_sal(sal_av, "SAL-AV") if eff_include_av else [None] * n_act

        eff_lr = tuple(range(n_act)) if lr_perm is None else tuple(int(p) for p in lr_perm)
        _require_prim(len(eff_lr) == n_act, "CLIQUE-LR-LEN", f"len(lr_perm)={len(eff_lr)} != {n_act}")

        for idx_check in (
            *c_list,
            *w_list,
            *(x for x in sal_go_list if x is not None),
            *(x for x in sal_av_list if x is not None),
        ):
            _require_prim(0 <= idx_check < self.n_coords, "CLIQUE-COORD", f"coord={idx_check} out of [0, {self.n_coords})")

        total_pegs = (2 * n_act) if eff_include_av else n_act
        extra_terms = 2
        max_peers = (total_pegs - 1) if cross_action_shunt else (1 if eff_include_av else 0)
        _require_prim(max_peers + extra_terms <= MAX_DEG_IN, "CLIQUE-DEG-IN", f"Clique degree exceeds {MAX_DEG_IN}")

        go_sheet = self.alloc_sheet(f"{name}_go", n_act, eff_lr, tier=tier, chart=chart, block=block, role="conserved_memory_peg_go", dormant_at_birth=dormant_at_birth)
        av_sheet: ChartSheet | None = None
        if eff_include_av:
            av_sheet = self.alloc_sheet(f"{name}_av", n_act, eff_lr, tier=tier, chart=chart, block=block, role="conserved_memory_peg_av", dormant_at_birth=dormant_at_birth)

        go_coords = go_sheet.coords
        av_coords = av_sheet.coords if av_sheet is not None else ()
        all_coords = go_coords + av_coords

        for k in range(n_act):
            g_c = go_coords[k]
            self.add_term(g_c, +1, MAX_TUPLE_MULT, (g_c, g_c))
            if sal_go_list[k] is not None:
                self.add_term(g_c, +1, m_cred, (w_list[k], c_list[k], int(sal_go_list[k])))
            self.structural_latch_coords.append(g_c)

            if av_sheet is not None:
                a_c = av_coords[k]
                self.add_term(a_c, +1, MAX_TUPLE_MULT, (a_c, a_c))
                if sal_av_list[k] is not None:
                    self.add_term(a_c, +1, m_cred, (w_list[k], c_list[k], int(sal_av_list[k])))
                self.structural_latch_coords.append(a_c)

        if cross_action_shunt:
            for p_i in all_coords:
                for p_j in all_coords:
                    if p_j != p_i:
                        self.add_term(p_i, 0, c_shunt, (p_j,))
        elif av_sheet is not None:
            for k in range(n_act):
                self.add_term(go_coords[k], 0, c_shunt, (av_coords[k],))
                self.add_term(av_coords[k], 0, c_shunt, (go_coords[k],))

        return {
            "go_sheet": go_sheet,
            "av_sheet": av_sheet,
            "go_coords": go_coords,
            "av_coords": av_coords,
            "all_coords": all_coords,
            "clique_shunt_mult": c_shunt,
            "d0_threshold": CLIQUE_REVERSAL_SHUNT_DENOM_THRESHOLD,
        }

    def build_csr(self) -> TheiaCircuit:
        return build_csr_from_incoming(
            self.n_coords,
            self.incoming,
            sens_idx=self.sens_idx,
            mot_idx=self.mot_idx,
            name=self.name,
        )


NonNegativeAssembler = NonNegativeChartAssembler


# =============================================================================
# 2. Eight Certified Domain-Blind Structural Lifters
# =============================================================================


def phase_ring(
    phases: int,
    *,
    erase_mode: Literal["self_decay", "opponent_shunt"] = "self_decay",
    shunt_mult: int = 4,
) -> TheiaCircuit:
    """Circulating `n >= 3` phase ring (`TheiaDelayedMemory.ringGraph` / `Tier B1`).

    - `erase_mode="self_decay"`: exact `TheiaDelayedMemory.ringGraph n` (`[(+1, 8, [(i - 1) % n])]`),
      advancing a single cue by one site per tick with exact `0` on non-active phases.
    - `erase_mode="opponent_shunt"`: adds forward-erasing denominator shunt `(0, shunt_mult, [(i + 1) % n])`
      suppressing trailing residual under persistent cues.
    """
    n = _size(phases, 3)
    _require_prim(erase_mode in ("self_decay", "opponent_shunt"), "RING-MODE", f"Invalid erase_mode={erase_mode!r}")
    rows: list[list[tuple[int, int, tuple[int, ...]]]] = []
    for i in range(n):
        row: list[tuple[int, int, tuple[int, ...]]] = [(1, 8, ((i - 1) % n,))]
        if erase_mode == "opponent_shunt":
            m_sh = _size(shunt_mult, 1)
            _require_prim(m_sh <= MAX_TUPLE_MULT, "RING-SHUNT", f"shunt_mult={m_sh} > {MAX_TUPLE_MULT}")
            row.append((0, m_sh, ((i + 1) % n,)))
        rows.append(row)
    return build_csr_from_incoming(n, rows, sens_idx=range(n), mot_idx=(0,), name=f"phase_ring_{erase_mode}")


def encode_signed_dual_rail(values: Sequence[Fraction | float | str | int]) -> list[Fraction]:
    """Encode signed values `x in (-1, 1)` onto nonnegative dual rails `(z_i^+, z_i^-) = (max(x, 0), max(-x, 0))`."""
    out: list[Fraction] = []
    for raw in values:
        x = coerce_exact_fraction(raw)
        _require_prim(Fraction(-1, 1) < x < Fraction(1, 1), "DUAL-RAIL-RANGE", f"Signed value {x} outside (-1, 1)")
        if x >= 0:
            out.extend([x, Fraction(0, 1)])
        else:
            out.extend([Fraction(0, 1), -x])
    return out


def decode_signed_dual_rail(z_rails: Sequence[Fraction | float | str | int]) -> list[Fraction]:
    """Decode nonnegative dual rails `(z_0^+, z_0^-, ...)` back to signed values `z_i^+ - z_i^-`."""
    _require_prim(len(z_rails) % 2 == 0, "DUAL-RAIL-LEN", f"Dual-rail length {len(z_rails)} must be even")
    out: list[Fraction] = []
    for i in range(0, len(z_rails), 2):
        out.append(coerce_exact_fraction(z_rails[i]) - coerce_exact_fraction(z_rails[i + 1]))
    return out


def dual_rail_signed_pair(
    n_logical: int,
    *,
    shunt_mult: int = 4,
    self_hold_mult: int = 0,
) -> dict[str, Any]:
    """Construct `Tier B1` / divisive-brake bandpass non-negative dual-rail lifting `(z_i^+, z_i^-)` with mutual rail shunts.

    Coordinates `2*i` (`pos`) and `2*i + 1` (`neg`) carry mutually inhibitory `(0, shunt_mult, (opp,))`
    shunts (plus optional quadratic self-hold `(+1, self_hold_mult, (c, c))` when `self_hold_mult > 0`).
    """
    n = _size(n_logical, 1)
    m_sh = _size(shunt_mult, 1)
    _require_prim(m_sh <= MAX_TUPLE_MULT, "DUAL-RAIL-SHUNT", f"shunt_mult={m_sh} > {MAX_TUPLE_MULT}")
    m_hold = int(self_hold_mult)
    _require_prim(0 <= m_hold <= MAX_TUPLE_MULT, "DUAL-RAIL-HOLD", f"self_hold_mult={m_hold} outside 0..8")
    rows: list[list[tuple[int, int, tuple[int, ...]]]] = []
    pos_coords: list[int] = []
    neg_coords: list[int] = []
    for i in range(n):
        p_c, n_c = 2 * i, 2 * i + 1
        pos_coords.append(p_c)
        neg_coords.append(n_c)
        r_p: list[tuple[int, int, tuple[int, ...]]] = [(0, m_sh, (n_c,))]
        r_n: list[tuple[int, int, tuple[int, ...]]] = [(0, m_sh, (p_c,))]
        if m_hold > 0:
            r_p.append((1, m_hold, (p_c, p_c)))
            r_n.append((1, m_hold, (n_c, n_c)))
        rows.append(r_p)
        rows.append(r_n)
    csr = build_csr_from_incoming(2 * n, rows, sens_idx=range(2 * n), mot_idx=range(2 * n), name="dual_rail_signed")
    return {
        "csr": csr,
        "plan": Physics(csr),
        "n_logical": n,
        "pos_coords": tuple(pos_coords),
        "neg_coords": tuple(neg_coords),
        "encode": encode_signed_dual_rail,
        "decode": decode_signed_dual_rail,
    }


def simplex_reservoir(
    rate: Fraction | float | str | int,
    *,
    fast_rate: Fraction | float | str | int | None = None,
    coupling_mult: int = 4,
) -> Physics:
    """Conserved two-pool simplex `(z_0, z_1)` or slow-fast coupled reservoir.

    - `fast_rate=None`: 2-coordinate conserved simplex (`z_0 + z_1 == 1`) sharing `rate in (0, 1]`.
    - `fast_rate` provided (`0 < rate < fast_rate <= 1`): 3-coordinate slow-fast system where `(0, 1)` form
      the slow conserved foundation (`rate`) and coordinate `2` is a fast surface node (`fast_rate`) driven
      from the slow foundation via `(+1, coupling_mult, (0,))`, exhibiting post-stressor hysteresis.
    """
    r_slow = coerce_exact_fraction(rate)
    if fast_rate is None:
        graph = build_csr_from_incoming(2, [[], []], sens_idx=(0,), mot_idx=(1,), name="simplex_reservoir")
        return Physics(graph, rates=(r_slow, r_slow), complement_pairs=((0, 1),))
    r_fast = coerce_exact_fraction(fast_rate)
    _require_prim(r_slow < r_fast <= Fraction(1, 1), "SLOW-FAST-RATES", f"Expected 0 < rate ({r_slow}) < fast_rate ({r_fast}) <= 1")
    m_c = _size(coupling_mult, 1)
    _require_prim(m_c <= MAX_TUPLE_MULT, "RESERVOIR-MULT", f"coupling_mult={m_c} > {MAX_TUPLE_MULT}")
    graph = build_csr_from_incoming(
        3,
        [[], [], [(1, m_c, (0,))]],
        sens_idx=(0, 2),
        mot_idx=(0, 1, 2),
        name="slow_fast_simplex_reservoir",
    )
    return Physics(graph, rates=(r_slow, r_slow, r_fast), complement_pairs=((0, 1),))


def delay_ladder(stages: int) -> TheiaCircuit:
    """Transport a pulse from site `0` to site `L` in exact `L` ticks via `m = 8` unary relays (`Tier B3`)."""
    length = _size(stages, 1)
    return build_csr_from_incoming(
        length + 1,
        [[]] + [[(1, 8, (i,))] for i in range(length)],
        sens_idx=(0,),
        mot_idx=(length,),
        name="delay_ladder",
    )


def quorum_tree_latency(inputs: int, *, restore_gain: bool = True) -> int:
    """Exact synchronous tick latency from leaf impulse to root output for `quorum_tree(inputs, restore_gain)`."""
    n = _size(inputs, 2)
    merges = 0
    width = n
    while width > 1:
        width = (width + 2) // 3
        merges += 1
    if not restore_gain or merges <= 1:
        return merges
    return 2 * merges - 1


def quorum_tree(inputs: int, *, restore_gain: bool = True) -> TheiaCircuit:
    """Equal-latency `Order-3` conjunctive quorum tree over `K >= 2` leaves.

    When `restore_gain=True` (default), inserts an equal-latency `m = 8` unary gain-restoration stage
    between consecutive cubic merge levels whenever `depth >= 2` (`K >= 4`). Because `m = 8` maps any
    post-cubic active signal `>= 0.40` back above `0.69 > 1/2`, the root output stays strictly above
    `1/2` for arbitrarily large arity `K` (`K = 100`, `depth >= 6`, and beyond) while any single
    missing leaf propagates exact `0` to the root on every tick.
    """
    n = _size(inputs, 2)
    rows: list[list[tuple[int, int, tuple[int, ...]]]] = [[] for _ in range(n)]
    level = list(range(n))
    while len(level) > 1:
        start = len(rows)
        rows.extend([[(1, 8, tuple(level[j : j + 3]))] for j in range(0, len(level), 3)])
        level = list(range(start, len(rows)))
        if restore_gain and len(level) > 1:
            amp_start = len(rows)
            rows.extend([[(1, 8, (cid,))] for cid in level])
            level = list(range(amp_start, len(rows)))
    return build_csr_from_incoming(len(rows), rows, sens_idx=range(n), mot_idx=level, name="quorum_tree")


def sheaf_lag_fiber(n_channels: int, lag_depths: Sequence[int]) -> dict[str, Any]:
    """Multi-ledger lag-equalizing alignment fiber (multi-channel sheaf alignment).

    Channel `i` with intrinsic reporting lag `lag_depths[i] >= 0` is padded with `max_lag - lag_depths[i]`
    unary `m = 8` delay hops so every channel arrives at its synchronous comparison port on the exact same
    global tick `max_lag`.
    """
    n = _size(n_channels, 1)
    _require_prim(len(lag_depths) == n, "SHEAF-LAG-LEN", f"len(lag_depths)={len(lag_depths)} != {n}")
    lags = [_size(d, 0) for d in lag_depths]
    max_lag = max(lags)
    rows: list[list[tuple[int, int, tuple[int, ...]]]] = [[] for _ in range(n)]
    input_coords = tuple(range(n))
    aligned_coords: list[int] = []
    pad_hops: list[int] = []
    for ch in range(n):
        hops = max_lag - lags[ch]
        pad_hops.append(hops)
        cur = ch
        for _ in range(hops):
            nxt = len(rows)
            rows.append([(1, 8, (cur,))])
            cur = nxt
        aligned_coords.append(cur)
    csr = build_csr_from_incoming(
        len(rows),
        rows,
        sens_idx=input_coords,
        mot_idx=tuple(aligned_coords),
        name="sheaf_lag_fiber",
    )
    return {
        "csr": csr,
        "plan": Physics(csr),
        "input_coords": input_coords,
        "aligned_coords": tuple(aligned_coords),
        "max_lag": max_lag,
        "pad_hops": tuple(pad_hops),
    }


def weber_ratiometric_gauge(
    value: Fraction | float | str | int,
    reference: Fraction | float | str | int,
) -> dict[str, Any]:
    """Scale-invariant Weber ratiometric gauge `x / (x + ref)` + `O(1/M)` local sensitivity."""
    x = coerce_exact_fraction(value)
    scale = coerce_exact_fraction(reference)
    _require_prim(x >= 0 and scale > 0, "GAUGE", "expected nonnegative input and positive reference")
    den = x + scale
    drive = x / den
    # Exact derivative d(x / (x + scale)) / dx = scale / (x + scale)^2
    local_sensitivity = scale / (den * den)
    return {
        "drive": drive,
        "local_sensitivity": local_sensitivity,
        "scale_ratio": x / scale,
        "weber_saturated": bool(x >= 10 * scale),
    }


def ratiometric_drive(
    value: Fraction | float | str | int,
    reference: Fraction | float | str | int,
) -> Fraction:
    """Normalize a nonnegative extensive input against a positive local scale (`x / (x + ref)`)."""
    return weber_ratiometric_gauge(value, reference)["drive"]


def capability_diode() -> TheiaCircuit:
    """Zero-backflow 2-way capability diode (`payload ∧ key`)."""
    return build_csr_from_incoming(
        3,
        [[], [], [(1, 8, (0, 1))]],
        sens_idx=(0, 1),
        mot_idx=(2,),
        name="capability_diode",
    )


def impedance_adapter_diode(
    *,
    mode: Literal["capability_token", "spence_escrow"] = "capability_token",
    quorum_k: int = 3,
    shunt_mult: int = 6,
) -> TheiaCircuit:
    """Zero-backflow capability diode (`capability_token`) or proof-carrying `Order-3` escrow adapter (`spence_escrow`).

    - `mode="capability_token"`: 3-node `Order-2` diode `(payload=0, key=1) -> out=2` (`0` backflow edges).
    - `mode="spence_escrow"`: combines a `quorum_k`-input gain-restored escrow quorum (`coords 0..quorum_k-1`)
      with `payload` (`coord q_end`) and `key` (`coord q_end + 1`) into a gated `Order-3` actuation port
      `(payload, key, escrow_quorum_root)` protecting a downstream core latch from unverified denominator floods
      (costly separating impedance adapter).
    """
    _require_prim(mode in ("capability_token", "spence_escrow"), "DIODE-MODE", f"Invalid mode={mode!r}")
    if mode == "capability_token":
        return capability_diode()
    k = _size(quorum_k, 2)
    m_sh = _size(shunt_mult, 1)
    _require_prim(m_sh <= MAX_TUPLE_MULT, "DIODE-SHUNT", f"shunt_mult={m_sh} > {MAX_TUPLE_MULT}")
    q_csr = quorum_tree(k, restore_gain=True)
    # Copy quorum tree rows, then append payload, key, gated_actuate, protected_core
    rows: list[list[tuple[int, int, tuple[int, ...]]]] = [[] for _ in range(q_csr.n_coords)]
    for i in range(q_csr.n_coords):
        for e in range(int(q_csr.row_off[i]), int(q_csr.row_off[i + 1])):
            meta = int(q_csr.edges["meta"][e])
            sg = (meta & 0xF) - 1
            mult = meta >> 4
            facs = [int(q_csr.edges["j0"][e])]
            if int(q_csr.edges["j1"][e]) >= 0:
                facs.append(int(q_csr.edges["j1"][e]))
            if int(q_csr.edges["j2"][e]) >= 0:
                facs.append(int(q_csr.edges["j2"][e]))
            rows[i].append((sg, mult, tuple(facs)))
    q_root = int(q_csr.mot_idx[0])
    payload_idx = len(rows)
    rows.append([])
    key_idx = len(rows)
    rows.append([])
    actuate_idx = len(rows)
    rows.append([(1, 8, (payload_idx, key_idx, q_root))])
    core_idx = len(rows)
    rows.append([(1, 8, (core_idx, core_idx)), (0, m_sh, (actuate_idx,))])
    sens = tuple(range(k)) + (payload_idx, key_idx)
    return build_csr_from_incoming(
        len(rows),
        rows,
        sens_idx=sens,
        mot_idx=(actuate_idx, core_idx),
        name="spence_escrow_impedance_adapter",
    )


# =============================================================================
# 3. Charge-Balanced Energy-Arousal (`O_E` / `O_L`) & Curvature Revision (`O_P` / `O_G`) Builders
# =============================================================================


def circulant_pairs(n: int, d: int) -> list[tuple[int, int]]:
    """Birth-graph ring `C_n(1..d)`: `n` ports each linked to `d` nearest neighbors on each side."""
    n_i = _size(n, 3)
    d_i = _size(d, 1)
    return sorted({(min(a, (a + k) % n_i), max(a, (a + k) % n_i)) for a in range(n_i) for k in range(1, d_i + 1)})


def build_energy_arousal_gate(
    n_ports: int,
    *,
    pairs: Sequence[tuple[int, int]] | None = None,
    local_gates: bool = False,
    blocks: Sequence[int] | None = None,
    write_mode: Literal["sum", "diff"] = "sum",
    memory_rate: Fraction | float | str = Fraction(1, 32),
) -> dict[str, Any]:
    """Build exact native `TheiaCircuit` + `Physics` plan for the `O_E` (global) / `O_L` (local) energy-arousal gate.

    Every interaction compiles natively at arity `<= 3`:
      - Energy arousal on `G_k`: `(+1, 1, (x_a, x_a))` (always `>= 0`, non-inverting!) + familiarity `(+1, 1, (x_a, x_b, H_ab))`
      - Inhibitory twin on `I_k`: familiarity `(+1, 1, (x_a, x_b, H_ab))` (tracks `G_k`, zero energy drive)
      - Balanced recall on `x_a`: `(+1, 2, (G_k, x_a))` + `(+1, 1, (x_b, H_ab, G_k))` + `(-1, 1, (x_b, H_ab, I_k))`
      - Link write + silent triangle plaquettes on `H_ab`: `(+1, 1, (x_a, x_b, G_k))` + `(±1, 1, (x_a, x_b, I_k))`
        + `(+1, 1, (H_ac, H_cb))` for every triangle `(a, b, c)`.
    """
    n = _size(n_ports, 2)
    _require_prim(write_mode in ("sum", "diff"), "OE-WRITE", f"write_mode must be 'sum' or 'diff', got {write_mode!r}")
    r_mem = coerce_exact_fraction(memory_rate)
    link_pairs = list(itertools.combinations(range(n), 2)) if pairs is None else sorted(
        {(min(int(a), int(b)), max(int(a), int(b))) for a, b in pairs if int(a) != int(b)}
    )
    if blocks is not None:
        _require_prim(len(blocks) == n, "OE-BLOCKS", f"len(blocks)={len(blocks)} != {n}")
        blk = [int(b) for b in blocks]
        local_gates = True
        nb = max(blk) + 1
    elif local_gates:
        blk = list(range(n))
        nb = n
    else:
        blk = [0] * n
        nb = 1

    ports = tuple(range(n))
    g_coords = tuple(range(n, n + nb))
    i_coords = tuple(range(n + nb, n + 2 * nb))
    link_base = n + 2 * nb
    link_map = {p: link_base + j for j, p in enumerate(link_pairs)}
    n_total = link_base + len(link_pairs)

    rows: list[list[tuple[int, int, tuple[int, ...]]]] = [[] for _ in range(n_total)]
    hs = 1 if write_mode == "sum" else -1

    # Energy arousal terms {G_k, x_a, x_a}
    for a in range(n):
        gk = g_coords[blk[a]]
        rows[gk].append((1, 1, (a, a)))
        rows[a].append((1, 2, (gk, a)))

    # Gated recall, writing, and inhibitory twin rows
    for a, b in link_pairs:
        hab = link_map[(a, b)]
        gate_ks = sorted({blk[a], blk[b]}) if local_gates else [0]
        for k in gate_ks:
            gk = g_coords[k]
            ik = i_coords[k]
            rows[a].append((1, 1, (b, hab, gk)))
            rows[b].append((1, 1, (a, hab, gk)))
            rows[hab].append((1, 1, (a, b, gk)))
            rows[gk].append((1, 1, (a, b, hab)))
            rows[a].append((-1, 1, (b, hab, ik)))
            rows[b].append((-1, 1, (a, hab, ik)))
            rows[hab].append((hs, 1, (a, b, ik)))
            rows[ik].append((1, 1, (a, b, hab)))

    # Triangle plaquettes {H_ab, H_bc, H_ac} for silent consolidation & revision
    for a, b, c in itertools.combinations(range(n), 3):
        if (a, b) in link_map and (b, c) in link_map and (a, c) in link_map:
            hab, hbc, hac = link_map[(a, b)], link_map[(b, c)], link_map[(a, c)]
            rows[hab].append((1, 1, (hac, hbc)))
            rows[hbc].append((1, 1, (hab, hac)))
            rows[hac].append((1, 1, (hab, hbc)))

    csr = build_csr_from_incoming(
        n_total,
        rows,
        sens_idx=ports,
        mot_idx=ports,
        name=f"energy_arousal_gate_{'OL' if local_gates else 'OE'}",
    )
    rates = [Fraction(1, 1)] * link_base + [r_mem] * len(link_pairs)
    return {
        "csr": csr,
        "plan": Physics(csr, rates=rates),
        "kind": "O_L" if local_gates else "O_E",
        "ports": ports,
        "arousal_coords": g_coords,
        "inhibitor_coords": i_coords,
        "link_map": link_map,
        "rates": tuple(rates),
    }


def build_curvature_revision_network(
    n_ports: int,
    *,
    kind: Literal["P", "G"] = "P",
    memory_rate: Fraction | float | str = Fraction(1, 32),
) -> dict[str, Any]:
    """Build exact native `TheiaCircuit` + `Physics` plan for silent curvature revision (`O_P` / `O_G`).

    - `kind="P"`: ports `x_a` + links `H_ab` with hopping `{x_a, x_b, H_ab}` and triangle plaquettes
      `{H_ab, H_bc, H_ac}` (strictly rest-safe: `x = 0` stays `0` while links revise silently via plaquettes).
    - `kind="G"`: adds companions `m_a` and neutral arousal `G` with `{x_a, m_a}`, `{G, x_a, m_a}`,
      gated hopping `{x_a, x_b, H_ab, G}`, and triangle plaquettes `{H_ab, H_bc, H_ac}`.
    """
    n = _size(n_ports, 3)
    _require_prim(kind in ("P", "G"), "CURV-KIND", f"kind must be 'P' or 'G', got {kind!r}")
    r_mem = coerce_exact_fraction(memory_rate)
    ports = tuple(range(n))
    cur = n
    companions: tuple[int, ...] = ()
    arousal_coord: int | None = None
    if kind == "G":
        companions = tuple(range(cur, cur + n))
        cur += n
        arousal_coord = cur
        cur += 1
    link_pairs = list(itertools.combinations(range(n), 2))
    link_base = cur
    link_map = {p: link_base + j for j, p in enumerate(link_pairs)}
    n_total = link_base + len(link_pairs)

    rows: list[list[tuple[int, int, tuple[int, ...]]]] = [[] for _ in range(n_total)]
    if kind == "P":
        for a, b in link_pairs:
            hab = link_map[(a, b)]
            rows[a].append((1, 1, (b, hab)))
            rows[b].append((1, 1, (a, hab)))
            rows[hab].append((1, 1, (a, b)))
    else:
        g_c = int(arousal_coord)  # type: ignore[arg-type]
        for a in range(n):
            ma = companions[a]
            rows[a].append((1, 1, (ma,)))
            rows[ma].append((1, 1, (a,)))
            rows[a].append((1, 1, (g_c, ma)))
            rows[ma].append((1, 1, (g_c, a)))
            rows[g_c].append((1, 1, (a, ma)))
        for a, b in link_pairs:
            hab = link_map[(a, b)]
            rows[a].append((1, 1, (b, hab, g_c)))
            rows[b].append((1, 1, (a, hab, g_c)))
            rows[hab].append((1, 1, (a, b, g_c)))
            rows[g_c].append((1, 1, (a, b, hab)))

    for a, b, c in itertools.combinations(range(n), 3):
        hab, hbc, hac = link_map[(a, b)], link_map[(b, c)], link_map[(a, c)]
        rows[hab].append((1, 1, (hac, hbc)))
        rows[hbc].append((1, 1, (hab, hac)))
        rows[hac].append((1, 1, (hab, hbc)))

    csr = build_csr_from_incoming(
        n_total,
        rows,
        sens_idx=ports,
        mot_idx=ports,
        name=f"curvature_revision_O_{kind}",
    )
    rates = [Fraction(1, 1)] * link_base + [r_mem] * len(link_pairs)
    return {
        "csr": csr,
        "plan": Physics(csr, rates=rates),
        "kind": f"O_{kind}",
        "ports": ports,
        "companions": companions,
        "arousal_coord": arousal_coord,
        "link_map": link_map,
        "rates": tuple(rates),
    }


__all__ = [
    "CLIQUE_REVERSAL_SHUNT_DENOM_THRESHOLD",
    "ChartSheet",
    "DEFAULT_CONSERVED_CLIQUE_SHUNT_MULT",
    "MAX_DEG_IN",
    "MAX_TUPLE_MULT",
    "NonNegativeAssembler",
    "NonNegativeChartAssembler",
    "build_curvature_revision_network",
    "build_energy_arousal_gate",
    "capability_diode",
    "circulant_pairs",
    "decode_signed_dual_rail",
    "delay_ladder",
    "dual_rail_signed_pair",
    "encode_signed_dual_rail",
    "impedance_adapter_diode",
    "phase_ring",
    "quorum_tree",
    "quorum_tree_latency",
    "ratiometric_drive",
    "sheaf_lag_fiber",
    "simplex_reservoir",
    "weber_ratiometric_gauge",
]
