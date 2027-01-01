"""arche_dynamics.physics -- Fast `float32` CPU Stepper & Multi-Rate / Conserved-Simplex Execution Plans.

Theorem anchors (`AtlasTheory.Reflux` & `StructuralMorphologyLaws`):
  - `msl7_convex_relaxation_fixed_point_and_separatrix_invariance`: leaky integration
    `z' = (1 - r) z + r F(z, u)` (`r_i in (0, 1]`) preserves every fixed point and `6/11` separatrix.
  - `sm_conserved_two_pool_simplex_complement_lifting_vs_unlifted_drift`: disjoint complement pairs `(a, b)`
    with `target[b] = 1 - target[a]` and equal rates `r_a = r_b` preserve `z_a(t) + z_b(t) == 1` identically.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Sequence

import numpy as np

from .readout import bitwise_ulp_stats, critical_load_c_star, fixed_point_z_star, recon_step_exact, recon_step_f32
from .schema import (
    F32,
    GL_F32,
    G_F32,
    NonMutationGuard,
    TheiaCircuit,
    CircuitTerm,
    TAU_F32,
    TheiaRefusal,
    admit_f32_vector,
    coerce_exact_fraction,
    coerce_circuit,
    csr_to_exact_incoming,
    theia_check,
)


class FastReconStepperF32:
    """Pre-indexed `float32` Cost-and-Strain stepper reproducing `readout.recon_step_f32(...)["z_recon"]` bit-for-bit."""

    def __init__(
        self,
        csr_like: Any,
        *,
        g: np.float32 = G_F32,
        g_l: np.float32 = GL_F32,
        tau: np.float32 = TAU_F32,
    ) -> None:
        csr = coerce_circuit(csr_like)
        self.csr: TheiaCircuit = csr
        self.n: int = int(csr.n_coords)
        self.n_sens: int = int(csr.sens_idx.size)
        self.sens_idx: np.ndarray = np.asarray(csr.sens_idx, dtype=np.intp)
        self.g = F32(g)
        self.g_l = F32(g_l)
        self.tau = F32(tau)
        roff = np.asarray(csr.row_off, dtype=np.int64)
        eds = csr.edges
        self.n_edges: int = int(eds.shape[0])
        self._j0 = np.asarray(eds["j0"], dtype=np.intp)
        j1 = np.asarray(eds["j1"], dtype=np.intp)
        j2 = np.asarray(eds["j2"], dtype=np.intp)
        self._m1 = j1 >= 0
        self._m2 = j2 >= 0
        self._any_m1 = bool(np.any(self._m1))
        self._any_m2 = bool(np.any(self._m2))
        self._j1m = j1[self._m1]
        self._j2m = j2[self._m2]
        meta = np.asarray(eds["meta"], dtype=np.uint32)
        sign = (meta & np.uint32(0xF)).astype(np.int32) - 1
        self._mult = (meta >> np.uint32(4)).astype(np.float32)
        deg = roff[1:] - roff[:-1]
        self.deg = deg
        self.max_deg: int = int(deg.max()) if self.n > 0 else 0
        slots: list[tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]] = []
        for d in range(self.max_deg):
            rows = np.flatnonzero(deg > d)
            eidx = roff[rows] + d
            sg = sign[eidx]
            pos = sg > 0
            neg = sg < 0
            slots.append((rows[pos], eidx[pos], rows[neg], eidx[neg], rows, eidx))
        self._slots = slots

    def u_full(self, u_sens: Any) -> np.ndarray:
        """Scatter a sensory vector (length `n_sens`) onto a full-length `float32` input vector."""
        u = np.zeros(self.n, dtype=np.float32)
        if u_sens is None or self.n_sens == 0:
            return u
        us = admit_f32_vector(u_sens, self.n_sens, "U-SENS-SHAPE", "u_sens")
        u[self.sens_idx] = us
        return u

    def step_full(
        self, z: np.ndarray, u_full: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        """One synchronous step returning `(z_next, S, D, y, den)` (all `float32`)."""
        n = self.n
        zo = admit_f32_vector(z, n, "Z-SHAPE", "z")
        uf = admit_f32_vector(u_full, n, "U-FULL-SHAPE", "u_full")
        s_acc = np.zeros(n, dtype=np.float32)
        d_acc = np.zeros(n, dtype=np.float32)
        if self.n_edges > 0:
            p = zo[self._j0].astype(np.float32, copy=True)
            if self._any_m1:
                p[self._m1] = np.multiply(p[self._m1], zo[self._j1m], dtype=np.float32)
            if self._any_m2:
                p[self._m2] = np.multiply(p[self._m2], zo[self._j2m], dtype=np.float32)
            mp = np.multiply(self._mult, p, dtype=np.float32)
            am = np.multiply(self._mult, np.abs(p), dtype=np.float32)
            for rp, ep, rn, en, rows, eidx in self._slots:
                if rp.size:
                    s_acc[rp] = np.add(s_acc[rp], mp[ep], dtype=np.float32)
                if rn.size:
                    s_acc[rn] = np.subtract(s_acc[rn], mp[en], dtype=np.float32)
                d_acc[rows] = np.add(d_acc[rows], am[eidx], dtype=np.float32)
        num = np.add(uf, np.multiply(self.g, s_acc, dtype=np.float32), dtype=np.float32)
        den = np.add(
            np.add(self.g_l, np.abs(uf), dtype=np.float32),
            np.multiply(self.g, d_acc, dtype=np.float32),
            dtype=np.float32,
        )
        active = (uf != F32(0.0)) | (d_acc != F32(0.0))
        y = np.zeros(n, dtype=np.float32)
        if np.any(active):
            y[active] = np.divide(num[active], den[active], dtype=np.float32)
        z_next = np.where(
            y > self.tau,
            np.subtract(y, self.tau, dtype=np.float32),
            np.where(y < F32(-self.tau), np.add(y, self.tau, dtype=np.float32), F32(0.0)),
        ).astype(np.float32)
        return z_next, s_acc, d_acc, y, den

    def step(self, z: np.ndarray, u_full: np.ndarray) -> np.ndarray:
        return self.step_full(z, u_full)[0]

    def rollout(self, z0: np.ndarray | None, u_sens: Any, steps: int) -> np.ndarray:
        """Run `steps` synchronous steps under a constant sensory frame from a copy of `z0` (zeros if `None`)."""
        z = np.zeros(self.n, dtype=np.float32) if z0 is None else admit_f32_vector(z0, self.n, "Z-SHAPE", "z0")
        uf = self.u_full(u_sens)
        for _ in range(int(steps)):
            z = self.step(z, uf)
        return z

    def verify_against_recon(self, z: np.ndarray, u_sens: Any = None) -> dict[str, Any]:
        """Bitwise `0`-ULP check of one step against canonical `readout.recon_step_f32`."""
        z_ref = recon_step_f32(self.csr, np.asarray(z, dtype=np.float32), u_sens)["z_recon"]
        z_fast = self.step(np.asarray(z, dtype=np.float32), self.u_full(u_sens))
        n_bad, max_ulp = bitwise_ulp_stats(z_fast, z_ref)
        return {"n_ulp_mismatch": int(n_bad), "max_ulp": int(max_ulp), "bit_exact": bool(n_bad == 0)}


class Physics:
    """Immutable `TheiaCircuit` bound to per-coordinate rates `r_i in (0, 1]` and conserved complement pairs `(a, b)`.

    Leaves `TheiaCircuit`'s binary layout completely untouched (so Direct-PTX GPU kernels stay `0`-ULP compatible
    whenever `is_unit_rate_unpaired` is `True`). Supports both full-coordinate drive `u` and sensory drive `u_sens`.
    """

    def __init__(
        self,
        csr: Any,
        *,
        rates: Sequence[Fraction | float | str | int] | None = None,
        complement_pairs: Sequence[tuple[int, int]] = (),
    ) -> None:
        self.csr: TheiaCircuit = coerce_circuit(csr)
        n = self.csr.n_coords
        try:
            self.rates: tuple[Fraction, ...] = (
                (Fraction(1, 1),) * n
                if rates is None
                else tuple(coerce_exact_fraction(r) for r in rates)
            )
        except Exception as exc:
            raise TheiaRefusal("THEIA[RATE]: expected finite rational rates") from exc
        theia_check(
            len(self.rates) == n and all(Fraction(0, 1) < r <= Fraction(1, 1) for r in self.rates),
            "RATE",
            "expected one rate in (0, 1] per coordinate",
        )
        self._r32 = np.asarray([float(r) for r in self.rates], dtype=np.float32)
        theia_check(bool(np.all(self._r32 > F32(0.0))), "RATE", "rate underflow in float32")

        used: set[int] = set()
        pairs: list[tuple[int, int]] = []
        for pair in complement_pairs:
            theia_check(
                len(pair) == 2
                and all(
                    isinstance(i, (int, np.integer)) and not isinstance(i, bool) and 0 <= int(i) < n
                    for i in pair
                ),
                "PAIR",
                "expected two valid coordinate indices",
            )
            a, b = int(pair[0]), int(pair[1])
            theia_check(a != b and a not in used and b not in used, "PAIR", "complement pairs must be disjoint")
            theia_check(self.rates[a] == self.rates[b], "PAIR", "paired coordinates must share equal rates")
            theia_check(
                int(self.csr.row_off[b]) == int(self.csr.row_off[b + 1]),
                "PAIR",
                "dependent complement coordinate cannot have incoming hyperedges",
            )
            pairs.append((a, b))
            used.add(a)
            used.add(b)
        self.pairs: tuple[tuple[int, int], ...] = tuple(pairs)
        self._fast = FastReconStepperF32(self.csr)
        self._incoming: list[list[CircuitTerm]] | None = None

    @property
    def is_unit_rate_unpaired(self) -> bool:
        """True iff every coordinate runs at unit rate `r_i == 1` with zero complement pairs (PTX-eligible)."""
        return len(self.pairs) == 0 and all(r == 1 for r in self.rates)

    def require_ptx_compatible(self) -> None:
        theia_check(
            self.is_unit_rate_unpaired,
            "PTX-MULTIRATE-UNSUPPORTED",
            "Direct-PTX GPU stepper supports unit-rate unpaired TheiaCircuit graphs only",
        )

    def expand_u_sens_exact(self, u_sens: Sequence[Fraction | float | str | int] | None) -> list[Fraction]:
        n = self.csr.n_coords
        out = [Fraction(0, 1)] * n
        if u_sens is None or self.csr.sens_idx.size == 0:
            return out
        theia_check(
            len(u_sens) == int(self.csr.sens_idx.size),
            "U-SENS-SHAPE",
            f"len(u_sens)={len(u_sens)} != {int(self.csr.sens_idx.size)}",
        )
        for k, idx in enumerate(self.csr.sens_idx.tolist()):
            out[int(idx)] = coerce_exact_fraction(u_sens[k])
        return out

    def expand_u_sens_f32(self, u_sens: Any) -> np.ndarray:
        return self._fast.u_full(u_sens)

    def _resolve_u_exact(
        self,
        u: Sequence[Fraction | float | str | int] | None,
        u_sens: Sequence[Fraction | float | str | int] | None,
    ) -> list[Fraction]:
        theia_check(not (u is not None and u_sens is not None), "DRIVE-CONFLICT", "Pass at most one of u or u_sens")
        if u_sens is not None:
            return self.expand_u_sens_exact(u_sens)
        if u is None:
            return [Fraction(0, 1)] * self.csr.n_coords
        theia_check(
            len(u) == self.csr.n_coords,
            "SHAPE",
            f"len(u)={len(u)} != n_coords={self.csr.n_coords}",
        )
        return [coerce_exact_fraction(v) for v in u]

    def _resolve_u_f32(self, u: Sequence[float] | np.ndarray | None, u_sens: Any) -> np.ndarray:
        theia_check(not (u is not None and u_sens is not None), "DRIVE-CONFLICT", "Pass at most one of u or u_sens")
        if u_sens is not None:
            return self.expand_u_sens_f32(u_sens)
        if u is None:
            return np.zeros(self.csr.n_coords, dtype=np.float32)
        return admit_f32_vector(u, self.csr.n_coords, "SHAPE", "u")

    def step_exact(
        self,
        z: Sequence[Fraction | int | str],
        u: Sequence[Fraction | int | str] | None = None,
        *,
        u_sens: Sequence[Fraction | int | str] | None = None,
    ) -> list[Fraction]:
        n = self.csr.n_coords
        theia_check(len(z) == n, "SHAPE", f"len(z)={len(z)} != n_coords={n}")
        drive = self._resolve_u_exact(u, u_sens)
        if self._incoming is None:
            self._incoming = csr_to_exact_incoming(self.csr)
        prev = [coerce_exact_fraction(v) for v in z]
        target = list(recon_step_exact(self._incoming, prev, drive)["z_recon"])
        for a, b in self.pairs:
            theia_check(
                0 <= prev[a] <= 1 and 0 <= prev[b] <= 1 and prev[a] + prev[b] == 1 and drive[b] == 0,
                "SIMPLEX",
                "expected normalized simplex pair z[a]+z[b]==1 and zero drive on dependent coordinate",
            )
            theia_check(0 <= target[a] <= 1, "SIMPLEX", "primary target leaves [0, 1]")
            target[b] = Fraction(1, 1) - target[a]
        return [(Fraction(1, 1) - r) * v + r * y for v, y, r in zip(prev, target, self.rates)]

    def step_f32(
        self,
        z: Sequence[float] | np.ndarray,
        u: Sequence[float] | np.ndarray | None = None,
        *,
        u_sens: Any = None,
        guard_inputs: bool = False,
    ) -> np.ndarray:
        z_arr = np.asarray(z) if not isinstance(z, np.ndarray) else z
        u_arr = np.asarray(u) if (u is not None and not isinstance(u, np.ndarray)) else u
        ctx = NonMutationGuard(z_arr if guard_inputs else None, u_arr if guard_inputs else None)
        with ctx:
            prev = admit_f32_vector(z_arr, self.csr.n_coords, "SHAPE", "z")
            drive = self._resolve_u_f32(u_arr, u_sens)
            target = self._fast.step(prev, drive)
            if self.pairs:
                target = target.copy()
            for a, b in self.pairs:
                theia_check(
                    0.0 <= float(prev[a]) <= 1.0
                    and 0.0 <= float(prev[b]) <= 1.0
                    and float(drive[b]) == 0.0
                    and abs(float(prev[a]) + float(prev[b]) - 1.0) <= 8.0 * float(np.finfo(np.float32).eps),
                    "SIMPLEX",
                    "expected normalized simplex pair and zero drive on dependent coordinate",
                )
                theia_check(0.0 <= float(target[a]) <= 1.0, "SIMPLEX", "primary target leaves [0, 1]")
                target[b] = F32(1.0) - target[a]
            if self.is_unit_rate_unpaired:
                return target
            next_z = np.add(
                np.multiply(np.subtract(F32(1.0), self._r32, dtype=np.float32), prev, dtype=np.float32),
                np.multiply(self._r32, target, dtype=np.float32),
                dtype=np.float32,
            )
            for a, b in self.pairs:
                va = F32(min(1.0, max(0.0, float(next_z[a]))))
                next_z[a] = va
                next_z[b] = F32(1.0) - va
            return next_z

    def rollout_exact(
        self,
        z0: Sequence[Fraction | int | str],
        u_or_seq: Sequence[Any] | None = None,
        *,
        ticks: int,
        is_sequence: bool = False,
        use_u_sens: bool = False,
        max_exact_ticks: int = 24,
    ) -> list[list[Fraction]]:
        theia_check(0 <= int(ticks) <= int(max_exact_ticks), "EXACT-HORIZON", f"ticks={ticks} exceeds {max_exact_ticks}")
        cur = [coerce_exact_fraction(v) for v in z0]
        traj = [list(cur)]
        for t in range(int(ticks)):
            step_u = u_or_seq[t] if (is_sequence and u_or_seq is not None) else u_or_seq
            cur = self.step_exact(cur, None if use_u_sens else step_u, u_sens=step_u if use_u_sens else None)
            traj.append(list(cur))
        return traj

    def rollout_f32(
        self,
        z0: Sequence[float] | np.ndarray,
        u_or_seq: Sequence[Any] | np.ndarray | None = None,
        *,
        ticks: int,
        is_sequence: bool = False,
        use_u_sens: bool = False,
    ) -> np.ndarray:
        theia_check(int(ticks) >= 0, "HORIZON", f"ticks must be >= 0, got {ticks}")
        cur = admit_f32_vector(z0, self.csr.n_coords, "SHAPE", "z0")
        out = np.zeros((int(ticks) + 1, self.csr.n_coords), dtype=np.float32)
        out[0] = cur
        for t in range(int(ticks)):
            step_u = u_or_seq[t] if (is_sequence and u_or_seq is not None) else u_or_seq
            cur = self.step_f32(cur, None if use_u_sens else step_u, u_sens=step_u if use_u_sens else None)
            out[t + 1] = cur
        return out
