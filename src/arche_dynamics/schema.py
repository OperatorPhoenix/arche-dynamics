"""arche_dynamics.schema -- Canonical Saturating Hypergraph CSR, OL2 Nodup Guard & Exact Rational Primitives.

Standalone core schema depending solely on Python stdlib + NumPy (`-B -O`-safe, zero bare `assert`s).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
from typing import Any, Mapping, Sequence

import numpy as np

ARCHE_SCHEMA_VERSION: str = "arche_v1"
THEIA_SCHEMA_VERSION: str = ARCHE_SCHEMA_VERSION

# Canonical saturating hypergraph constants (`g = 11/32`, `g_L = 1/2`, `tau = 2^-20`)
G_EXACT: Fraction = Fraction(11, 32)
GL_EXACT: Fraction = Fraction(1, 2)
TAU_EXACT: Fraction = Fraction(1, 1 << 20)

F32 = np.float32
G_F32 = F32(11.0 / 32.0)
GL_F32 = F32(0.5)
TAU_F32 = F32(1.0 / 1048576.0)

# Binary-compatible 16-byte packed hyperedge dtype (`CircuitEdge16`):
# meta = ((mult & 0xFFFFFFF) << 4) | ((sign + 1) & 0xF), where sign in {-1, 0, +1}.
CIRCUIT_EDGE16_DTYPE = np.dtype(
    [("j0", "<i4"), ("j1", "<i4"), ("j2", "<i4"), ("meta", "<u4")],
    align=True,
)


class ArcheRefusal(RuntimeError):
    """Fail-closed refusal raised by ARCHĒ (`arche_dynamics`) on invalid hypergraphs, schedules, or state mutation."""


def arche_check(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise ArcheRefusal(f"ARCHE[{code}]: {detail}")


# Backward-compatible aliases for internal/lifted callers
TheiaRefusal = ArcheRefusal
theia_check = arche_check


def coerce_exact_fraction(val: Any) -> Fraction:
    """Coerce an int, Fraction, decimal string, or finite float cleanly to `Fraction` (rejects `bool`, `NaN`, `Inf`)."""
    if isinstance(val, Fraction):
        return val
    if isinstance(val, (bool, np.bool_)):
        raise TheiaRefusal(f"ARCHE[BOOL-FRACTION]: bool {val!r} is not a numeric scalar")
    if isinstance(val, (int, np.integer)):
        return Fraction(int(val), 1)
    if isinstance(val, str):
        s = val.strip()
        theia_check(bool(s), "BAD-FRACTION", "Empty string is not a rational number")
        try:
            return Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise TheiaRefusal(f"ARCHE[BAD-FRACTION]: Invalid rational string {val!r}") from exc
    if isinstance(val, (float, np.floating)):
        fv = float(val)
        theia_check(np.isfinite(fv), "NONFINITE-FRACTION", f"Expected finite number, got {val!r}")
        return Fraction(*fv.as_integer_ratio())
    raise TheiaRefusal(f"ARCHE[BAD-FRACTION]: Cannot convert {type(val).__name__} to Fraction")


def admit_f32_vector(raw: Any, expected_len: int, code: str, label: str) -> np.ndarray:
    """Strict 1D finite float32 vector admission: refuses `bool`/`np.bool_`, `NaN`, `Inf`, and shape mismatch."""
    if isinstance(raw, (str, bytes, Mapping)):
        raise TheiaRefusal(f"ARCHE[{code}]: {label} must be a 1D numeric sequence, got {type(raw).__name__}")
    raw_arr = raw if isinstance(raw, np.ndarray) else np.asarray(raw)
    if raw_arr.dtype == np.bool_:
        raise TheiaRefusal(f"ARCHE[BOOL-INPUT]: {label} must be numeric, not bool")
    if raw_arr.dtype == object:
        for item in raw_arr.ravel().tolist():
            if isinstance(item, (bool, np.bool_)):
                raise TheiaRefusal(f"ARCHE[BOOL-INPUT]: {label} contains bool element {item!r}")
    theia_check(raw_arr.shape == (expected_len,), code, f"{label} shape {raw_arr.shape} != ({expected_len},)")
    try:
        out = np.array(raw_arr, dtype=np.float32, copy=True)
    except (TypeError, ValueError) as exc:
        raise TheiaRefusal(f"ARCHE[{code}]: {label} cannot be converted to float32: {exc}") from exc
    theia_check(bool(np.all(np.isfinite(out))), "NONFINITE-INPUT", f"{label} contains non-finite value (NaN/Inf)")
    return out


def clamp_unit_fraction(val: Fraction, *, open_upper: bool = False) -> Fraction:
    """Clamp an exact `Fraction` to `[0, 1]` (or `[0, 1 - tau]` when `open_upper=True`)."""
    if val <= 0:
        return Fraction(0, 1)
    hi = Fraction(1, 1) - TAU_EXACT if open_upper else Fraction(1, 1)
    return hi if val >= hi else val


def format_exact_fraction(val: Fraction) -> str:
    """Canonical human- and JSON-friendly exact rational string (`'p/q'` or `'p'`)."""
    if max(abs(val.numerator).bit_length(), val.denominator.bit_length()) > 14000:
        return f"~{float(val):.12g} (exact_bits={abs(val.numerator).bit_length()}/{val.denominator.bit_length()})"
    return str(val.numerator) if val.denominator == 1 else f"{val.numerator}/{val.denominator}"


def encode_edge_meta(sign: int, mult: int) -> np.uint32:
    theia_check(sign in (-1, 0, 1), "BAD-SIGN", f"Hyperedge sign must be in {{-1, 0, +1}}, got {sign}")
    theia_check(1 <= int(mult) <= 0x0FFFFFFF, "BAD-MULT", f"Hyperedge mult must be >= 1, got {mult}")
    return np.uint32(((int(mult) & 0x0FFFFFFF) << 4) | ((int(sign) + 1) & 0xF))


def decode_edge_meta(meta: int | np.uint32) -> tuple[int, int]:
    m_int = int(meta)
    sign = (m_int & 0xF) - 1
    mult = m_int >> 4
    return sign, mult


def edge_factors(edges: np.ndarray, e_idx: int) -> list[int]:
    out = [int(edges["j0"][e_idx])]
    j1 = int(edges["j1"][e_idx])
    j2 = int(edges["j2"][e_idx])
    if j1 >= 0:
        out.append(j1)
    if j2 >= 0:
        out.append(j2)
    return out


@dataclass(frozen=True)
class CircuitTerm:
    """Exact-rational incoming monomial term `e = (sign, mult, factors)` (`1 <= k <= 3`)."""

    sign: int
    mult: int
    factors: tuple[int, ...]

    def eval_prod(self, z: Sequence[Fraction]) -> Fraction:
        acc = Fraction(1, 1)
        for j in self.factors:
            acc *= z[j]
        return acc


def term_exact(sign: int, mult: int, factors: Sequence[int]) -> CircuitTerm:
    """Canonical shorthand constructor for `CircuitTerm`."""
    return CircuitTerm(int(sign), int(mult), tuple(int(i) for i in factors))


@dataclass(frozen=True)
class TheiaCircuit:
    """Canonical CSR representation of a static Cost-and-Strain integer hypergraph."""

    name: str
    n_coords: int
    row_off: np.ndarray
    edges: np.ndarray
    sens_idx: np.ndarray
    mot_idx: np.ndarray


def coerce_circuit(obj: Any) -> TheiaCircuit:
    """Accept a `TheiaCircuit`, a duck-typed packed CSR object, or a dict specification without mutating caller data."""
    if isinstance(obj, TheiaCircuit):
        return obj
    if hasattr(obj, "n_coords") and hasattr(obj, "row_off") and hasattr(obj, "edges"):
        n = int(obj.n_coords)
        roff = np.ascontiguousarray(obj.row_off, dtype=np.int32)
        eds = np.ascontiguousarray(obj.edges, dtype=CIRCUIT_EDGE16_DTYPE)
        s_idx = np.ascontiguousarray(getattr(obj, "sens_idx", np.zeros(0, dtype=np.int32)), dtype=np.int32)
        m_idx = np.ascontiguousarray(getattr(obj, "mot_idx", np.zeros(0, dtype=np.int32)), dtype=np.int32)
        theia_check(roff.shape == (n + 1,), "CSR-SHAPE", f"row_off shape {roff.shape} != ({n + 1},)")
        theia_check(int(roff[0]) == 0 and int(roff[-1]) == int(eds.shape[0]), "CSR-BOUNDS", "Invalid row_off endpoints")
        return TheiaCircuit(
            name=str(getattr(obj, "name", "theia_circuit")),
            n_coords=n,
            row_off=roff,
            edges=eds,
            sens_idx=s_idx,
            mot_idx=m_idx,
        )
    if isinstance(obj, Mapping):
        if "row_off" in obj and "edges" in obj:
            n = int(obj["n_coords"])
            roff = np.ascontiguousarray(obj["row_off"], dtype=np.int32)
            eds = np.ascontiguousarray(obj["edges"], dtype=CIRCUIT_EDGE16_DTYPE)
            theia_check(roff.shape == (n + 1,), "CSR-SHAPE", f"row_off shape {roff.shape} != ({n + 1},)")
            theia_check(int(roff[0]) == 0 and int(roff[-1]) == int(eds.shape[0]), "CSR-BOUNDS", "Invalid row_off endpoints")
            return TheiaCircuit(
                name=str(obj.get("name", "theia_circuit")),
                n_coords=n,
                row_off=roff,
                edges=eds,
                sens_idx=np.ascontiguousarray(obj.get("sens_idx", ()), dtype=np.int32),
                mot_idx=np.ascontiguousarray(obj.get("mot_idx", ()), dtype=np.int32),
            )
        if "incoming" in obj:
            return build_csr_from_incoming(
                n_coords=int(obj["n_coords"]),
                incoming=obj["incoming"],
                sens_idx=obj.get("sens_idx", ()),
                mot_idx=obj.get("mot_idx", ()),
                name=str(obj.get("name", "theia_circuit")),
            )
    raise TheiaRefusal(f"THEIA[UNSUPPORTED-GRAPH]: Cannot coerce {type(obj).__name__} to TheiaCircuit")


def build_csr_from_incoming(
    n_coords: int,
    incoming: Sequence[Sequence[tuple[int, int, Sequence[int]] | CircuitTerm]] | Mapping[int, Sequence[Any]],
    sens_idx: Sequence[int] = (),
    mot_idx: Sequence[int] = (),
    *,
    name: str = "arche_hypergraph",
    enforce_nodup: bool = True,
) -> TheiaCircuit:
    """Compile per-coordinate incoming integer hyperedges `(sign, mult, factors)` (`1 <= k <= 3`) to `TheiaCircuit`.

    Enforces `OL2` `Nodup` uniqueness by default (rejecting duplicate same-sign or positive-cone
    factor tuples on any coordinate to prevent multiplicity smuggling above native budgets).
    """
    theia_check(n_coords >= 1, "N-COORDS", f"n_coords must be >= 1, got {n_coords}")
    row_off = np.zeros(n_coords + 1, dtype=np.int32)
    edge_rows: list[tuple[int, int, int, int]] = []
    for i in range(n_coords):
        terms = incoming[i] if not isinstance(incoming, Mapping) else incoming.get(i, ())
        seen_signed: set[tuple[int, tuple[int, ...]]] = set()
        seen_nonneg_factors: set[tuple[int, ...]] = set()
        for raw_t in terms:
            if isinstance(raw_t, CircuitTerm):
                sg, mult, facs = int(raw_t.sign), int(raw_t.mult), list(raw_t.factors)
            else:
                sg_raw, mult_raw, facs_seq = raw_t
                sg, mult = int(sg_raw), int(mult_raw)
                facs = [int(x) for x in facs_seq]
            theia_check(1 <= len(facs) <= 3, "EDGE-ORDER", f"Order k={len(facs)} outside 1..3 at coord {i}")
            for jf in facs:
                theia_check(0 <= jf < n_coords, "FACTOR-RANGE", f"Factor {jf} outside 0..{n_coords - 1}")
            if enforce_nodup:
                canon_facs = tuple(sorted(facs))
                signed_key = (sg, canon_facs)
                theia_check(
                    signed_key not in seen_signed,
                    "OL2-NODUP",
                    f"Duplicate hyperedge (sign={sg}, factors={canon_facs}) at coord {i}",
                )
                seen_signed.add(signed_key)
                if sg >= 0:
                    theia_check(
                        canon_facs not in seen_nonneg_factors,
                        "OL2-NODUP",
                        f"Duplicate positive-cone factor tuple {canon_facs} at coord {i}",
                    )
                    seen_nonneg_factors.add(canon_facs)
            j0 = facs[0]
            j1 = facs[1] if len(facs) >= 2 else -1
            j2 = facs[2] if len(facs) == 3 else -1
            edge_rows.append((j0, j1, j2, int(encode_edge_meta(sg, mult))))
        row_off[i + 1] = len(edge_rows)
    edges = np.zeros(len(edge_rows), dtype=CIRCUIT_EDGE16_DTYPE)
    for idx, (j0, j1, j2, meta) in enumerate(edge_rows):
        edges[idx]["j0"] = j0
        edges[idx]["j1"] = j1
        edges[idx]["j2"] = j2
        edges[idx]["meta"] = np.uint32(meta)
    return TheiaCircuit(
        name=name,
        n_coords=n_coords,
        row_off=row_off,
        edges=edges,
        sens_idx=np.asarray(list(sens_idx), dtype=np.int32),
        mot_idx=np.asarray(list(mot_idx), dtype=np.int32),
    )


def csr_to_exact_incoming(csr_like: Any) -> list[list[CircuitTerm]]:
    """Unpack `TheiaCircuit` into exact-rational `CircuitTerm` incoming lists."""
    csr = coerce_circuit(csr_like)
    out: list[list[CircuitTerm]] = []
    for i in range(csr.n_coords):
        row: list[CircuitTerm] = []
        for e in range(int(csr.row_off[i]), int(csr.row_off[i + 1])):
            sg, mult = decode_edge_meta(csr.edges["meta"][e])
            row.append(CircuitTerm(sg, mult, tuple(edge_factors(csr.edges, e))))
        out.append(row)
    return out


def save_csr_npz(csr_like: Any, path: str) -> None:
    """Serialize a `TheiaCircuit` cleanly to `.npz` (`theia_v1`)."""
    csr = coerce_circuit(csr_like)
    np.savez_compressed(
        path,
        schema_version=np.asarray(THEIA_SCHEMA_VERSION),
        name=np.asarray(csr.name),
        n_coords=np.asarray(csr.n_coords, dtype=np.int32),
        row_off=csr.row_off,
        edges=csr.edges,
        sens_idx=csr.sens_idx,
        mot_idx=csr.mot_idx,
    )


def load_csr_npz(path: str) -> TheiaCircuit:
    """Load a `TheiaCircuit` from a `.npz` archive (`theia_v1`)."""
    with np.load(path, allow_pickle=False) as data:
        name = str(data["name"].item()) if "name" in data else "loaded_csr"
        n_coords = int(data["n_coords"].item())
        return coerce_circuit(
            {
                "name": name,
                "n_coords": n_coords,
                "row_off": data["row_off"],
                "edges": data["edges"],
                "sens_idx": data["sens_idx"] if "sens_idx" in data else (),
                "mot_idx": data["mot_idx"] if "mot_idx" in data else (),
            }
        )


def state_sha256_fingerprint(arr: np.ndarray) -> str:
    """Byte-exact dtype + shape + raw-buffer SHA-256 fingerprint guaranteeing `0`-ULP non-mutation."""
    view = np.ascontiguousarray(arr)
    h = hashlib.sha256()
    h.update(f"{view.dtype.str}:{view.shape}:".encode("utf-8"))
    h.update(view.tobytes())
    return h.hexdigest()


class NonMutationGuard:
    """Context manager enforcing `0`-ULP (`0`-byte) caller array invariance across THEIA readouts."""

    def __init__(self, *arrays: np.ndarray | None) -> None:
        self._tracked: list[tuple[int, np.ndarray, str]] = []
        for idx, arr in enumerate(arrays):
            if isinstance(arr, np.ndarray):
                self._tracked.append((idx, arr, state_sha256_fingerprint(arr)))

    def verify(self) -> dict[str, Any]:
        for idx, arr, pre_hash in self._tracked:
            post_hash = state_sha256_fingerprint(arr)
            theia_check(
                post_hash == pre_hash,
                "CALLER-MUTATION",
                f"Caller array #{idx} mutated during THEIA read ({pre_hash[:12]} != {post_hash[:12]})",
            )
        return {
            "tracked_arrays": len(self._tracked),
            "fingerprints": [h for _, _, h in self._tracked],
            "mutated": False,
        }

    def __enter__(self) -> NonMutationGuard:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if exc_type is None:
            self.verify()


def verify_ol2_nodup(
    csr_like: Any,
    *,
    max_mult: int = 8,
    max_arity: int = 3,
    positive_cone: bool = False,
) -> dict[str, Any]:
    """Verify Lean `OL2` `Nodup` (`((G.incoming i).map factors).Nodup`), arity, and multiplicity bounds."""
    csr = coerce_circuit(csr_like)
    incoming = csr_to_exact_incoming(csr)
    max_seen_mult = 0
    max_seen_arity = 0
    total_edges = 0
    for i, row in enumerate(incoming):
        seen_raw: set[tuple[int, ...]] = set()
        seen_canon: set[tuple[int, ...]] = set()
        for t in row:
            total_edges += 1
            arity = len(t.factors)
            theia_check(1 <= arity <= max_arity, "OL2-ARITY", f"Coord {i} arity {arity} outside 1..{max_arity}")
            theia_check(1 <= t.mult <= max_mult, "OL2-MULT", f"Coord {i} mult {t.mult} outside 1..{max_mult}")
            if positive_cone:
                theia_check(t.sign in (0, 1), "OL2-POS-CONE", f"Coord {i} sign {t.sign} not in {{0, +1}}")
            raw_key = tuple(t.factors)
            canon_key = tuple(sorted(t.factors))
            theia_check(raw_key not in seen_raw, "OL2-NODUP", f"Duplicate factor list {raw_key} at coord {i}")
            theia_check(
                canon_key not in seen_canon,
                "OL2-NODUP",
                f"Permutation-duplicate factor tuple {canon_key} at coord {i}",
            )
            seen_raw.add(raw_key)
            seen_canon.add(canon_key)
            max_seen_mult = max(max_seen_mult, t.mult)
            max_seen_arity = max(max_seen_arity, arity)
    return {
        "n_coords": csr.n_coords,
        "n_edges": total_edges,
        "max_arity": max_seen_arity,
        "max_mult": max_seen_mult,
        "nodup_verified": True,
    }


OneLawCSR = TheiaCircuit
OneLawTermExact = CircuitTerm
ArcheHypergraph = TheiaCircuit
HyperedgeTerm = CircuitTerm
