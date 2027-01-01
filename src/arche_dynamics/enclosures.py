"""arche_dynamics.enclosures -- Self-Contained Exact Enclosures, Datasheets, Simplicial Hodge Betti & Hoel CE 2.0.

Standalone pure-math kernels (Python stdlib + NumPy only, zero bare `assert`s, `-B -O`-safe):
  1. Exact Bernstein polynomial (`RC-G-BERN`) and rational (`RATIONAL-CELL`) enclosures + typed `Verdict` / `decide`,
  2. Validated component datasheets (`entry`, `validate`, `issue`, `ref_verdict`, `ref_containment`,
     `bridge`, `compose`, `validate_composition`),
  3. Simplicial Eckmann-Hodge Laplacians `L_0, L_1, L_2` and Betti numbers (`compute_simplicial_hodge_betti`),
  4. Map-vs-territory simplicial nerve discrepancy (`audit_map_vs_territory_nerve`),
  5. Stabilized horizon quotient tower (`compute_horizon_quotient_tower`),
  6. Exact running-max Hoel Causal Emergence 2.0 multiscale apportionment & lumpability mirage certifier
     (`certify_hoel_ce2_multiscale`).
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import math
from math import comb
from typing import Any, Callable, Hashable, Mapping, Sequence

import numpy as np


# =============================================================================
# 1. Exact Typed Certificate Kernel (`RC-G-BERN`, `RATIONAL-CELL`, `decide`)
# =============================================================================

TWO, ONE, EVIDENCE = "two-sided", "one-sided", "evidence"
SIDEDNESS = (TWO, ONE, EVIDENCE)
REVERSE = "reverse-decision-bound"
FAMILIES = (None, REVERSE)

CLASSIFICATION = {
    "exact-identity": (TWO, None),
    "bernstein-enclosure": (ONE, None),
    "rational-enclosure": (ONE, None),
    "monotone-dc-enclosure": (ONE, None),
    "cone-membership": (TWO, None),
    "premise-check+written-theorem": (ONE, None),
    "series-enclosure": (ONE, None),
    "monotone-enclosure": (ONE, None),
    "squaring-verified-enclosure": (ONE, None),
    "softmax-enclosure": (ONE, None),
    "unimodal-enclosure": (ONE, None),
    "interval-extension-enclosure": (ONE, None),
    "composed-enclosure": (ONE, None),
    "native-class-enclosure": (ONE, None),
    "affine-form-enclosure": (ONE, None),
    "native-affine-form-enclosure": (ONE, None),
    "noncommutative-identity": (ONE, None),
    "deciding-set": (TWO, None),
    "selectope-enclosure": (ONE, None),
    "exhaustive-premise-check": (TWO, None),
    "executed-membership-check": (TWO, None),
    "sampled-premise-evidence": (EVIDENCE, None),
    "logit-box-predicate": (ONE, None),
    "behavior-predicate": (ONE, None),
    "native-behavior-predicate": (ONE, None),
    "subcube-sufficiency": (TWO, None),
    "regrouping-ceiling": (TWO, None),
    "cut-separability": (TWO, None),
    "recovered-program": (TWO, None),
    "finite-path": (TWO, None),
    "readout-elimination": (ONE, None),
    "readout-witness": (TWO, None),
    "readout-tie-elimination": (TWO, None),
    "readout-interior": (ONE, None),
    "readout-mass-bound": (ONE, None),
    "blockwise-block-contract": (ONE, None),
    "native-blockwise-block-contract": (ONE, None),
    "blockwise-composed-enclosure": (ONE, None),
    "native-blockwise-composed-enclosure": (ONE, None),
    "contract-license": (ONE, None),
    "reverse-decision-bound": (ONE, REVERSE),
    "native-reverse-decision-bound": (ONE, REVERSE),
    "readout-edit": (ONE, None),
    "readout-edit-mass-cap": (ONE, None),
    "readout-edit-preservation": (ONE, None),
    "reverse-decision-bound-ii": (ONE, REVERSE),
    "native-reverse-decision-bound-ii": (ONE, REVERSE),
    "datasheet-entry": (TWO, None),
    "readout-destination-witness": (TWO, None),
    "readout-destination-exclusion": (ONE, None),
    "readout-adjacency-exclusion": (ONE, None),
    "readout-routing": (ONE, None),
    "readout-routing-obstruction": (ONE, None),
    "readout-projected-destination-witness": (ONE, None),
    "reverse-decision-bound-llama": (ONE, REVERSE),
    "native-reverse-decision-bound-llama": (ONE, REVERSE),
    "program-agreement": (TWO, None),
    "nuisance-count": (TWO, None),
    "behavior-member-record": (TWO, None),
    "behavior-family-verdict": (ONE, None),
    "readout-funnel-ball": (ONE, None),
    "native-readout-funnel-ball": (ONE, None),
    "funnel-landing": (TWO, None),
    "activation-lipschitz": (ONE, None),
    "prompt-reachable-ball": (ONE, None),
    "program-agreement-n": (TWO, None),
    "reverse-decision-bound-iii": (ONE, REVERSE),
    "native-reverse-decision-bound-iii": (ONE, REVERSE),
    "reverse-decision-bound-llama-iii": (ONE, REVERSE),
    "native-reverse-decision-bound-llama-iii": (ONE, REVERSE),
}
KINDS = tuple(CLASSIFICATION)
ONE_SIDED = frozenset(k for k, (s, _) in CLASSIFICATION.items() if s != TWO)
EVIDENCE_KINDS = frozenset(k for k, (s, _) in CLASSIFICATION.items() if s == EVIDENCE)
REVERSE_KINDS = tuple(k for k, (_, f) in CLASSIFICATION.items() if f == REVERSE)

_OPS = {
    "<": lambda a, b: a < b,
    "<=": lambda a, b: a <= b,
    ">": lambda a, b: a > b,
    ">=": lambda a, b: a >= b,
    "==": lambda a, b: a == b,
    "!=": lambda a, b: a != b,
}


class Refusal(ValueError):
    """Typed refusal raised when exact enclosures or datasheet contracts fail closed."""

    def __init__(self, code: str, detail: str = ""):
        self.code = code
        super().__init__(f"{code}: {detail}" if detail else code)


def q(x: Any) -> Fraction:
    """Coerce one exact rational value; floats are refused."""
    if isinstance(x, bool):
        raise Refusal("bool-input", repr(x))
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    if isinstance(x, str):
        return Fraction(x.strip())
    if isinstance(x, float):
        raise Refusal("float-input", f"{x!r}: lift a float bound explicitly before it enters the kernel")
    raise Refusal("non-exact-input", f"{type(x).__name__}: {x!r}")


def qvec(xs: Sequence[Any]) -> tuple[Fraction, ...]:
    return tuple(q(x) for x in xs)


@dataclass(frozen=True)
class Predicate:
    name: str
    lhs: str
    op: str
    rhs: Fraction
    holds: bool


@dataclass(frozen=True)
class Verdict:
    """Outcome of one exact certificate: `emitted` holds every value compared by `predicates`."""

    kind: str
    theorem: str
    predicates: tuple[Predicate, ...]
    emitted: Mapping[str, Fraction] = field(default_factory=dict)
    notes: str = ""

    @property
    def holds(self) -> bool:
        return all(p.holds for p in self.predicates)

    def report(self) -> str:
        lines = [f"[{self.kind}] {self.theorem}: {'HOLDS' if self.holds else 'FAILS'}"]
        for p in self.predicates:
            lines.append(f" {p.name}: {p.lhs} {p.op} {p.rhs} ({self.emitted.get(p.lhs)}) -> {p.holds}")
        if self.notes:
            lines.append(f" note: {self.notes}")
        return "\n".join(lines)


def decide(
    kind: str,
    theorem: str,
    emitted: Mapping[str, Fraction],
    claims: Sequence[tuple[Any, ...]],
    notes: str = "",
) -> Verdict:
    """Evaluate decisive predicates `(name, emitted_key, op, rhs)` over exact emitted values."""
    if kind not in KINDS:
        raise Refusal("unknown-kind", kind)
    if not claims:
        raise Refusal("no-decisive-predicate", f"{theorem}: a verdict must compare at least one emitted value")
    preds: list[Predicate] = []
    for name, key, op, rhs in claims:
        if op not in _OPS:
            raise Refusal("unknown-operator", op)
        if key not in emitted:
            raise Refusal("predicate-on-unemitted-value", f"{name}: {key}")
        r = q(rhs)
        preds.append(Predicate(name, key, op, r, bool(_OPS[op](emitted[key], r))))
    return Verdict(kind, theorem, tuple(preds), dict(emitted), notes)


def exact_identity(
    terms: Sequence[Any],
    total: Any,
    theorem: str = "exact identity",
    claims: Sequence[tuple[Any, ...]] = (),
) -> Verdict:
    s = sum(qvec(terms), Fraction(0))
    t = q(total)
    em = {"sum": s, "total": t, "residual": s - t}
    return decide("exact-identity", theorem, em, [("residual zero", "residual", "==", 0), *claims])


def bernstein_coefficients(power: Sequence[Any], a: Any, b: Any, degree: int | None = None) -> tuple[Fraction, ...]:
    """Bernstein coefficients on `[a, b]` of `p(x) = sum_i power[i] x^i` at `degree >= deg p`."""
    c = list(qvec(power))
    a_q, b_q = q(a), q(b)
    if not a_q < b_q:
        raise Refusal("empty-interval", f"[{a_q}, {b_q}]")
    n = len(c) - 1 if degree is None else degree
    if n < len(c) - 1:
        raise Refusal("degree-below-polynomial", f"{n} < {len(c) - 1}")
    c += [Fraction(0)] * (n + 1 - len(c))
    h = b_q - a_q
    pt = [
        sum((c[i] * comb(i, j) * a_q ** (i - j) for i in range(j, n + 1)), Fraction(0)) * h ** j
        for j in range(n + 1)
    ]
    return tuple(
        sum((Fraction(comb(k, j), comb(n, j)) * pt[j] for j in range(k + 1)), Fraction(0))
        for k in range(n + 1)
    )


def polynomial_eval(power: Sequence[Any], x: Any) -> Fraction:
    xq = q(x)
    return sum((ci * xq ** i for i, ci in enumerate(qvec(power))), Fraction(0))


def polynomial_enclosure(
    power: Sequence[Any],
    a: Any,
    b: Any,
    degree: int | None = None,
    claims: Sequence[tuple[Any, ...]] = (),
) -> Verdict:
    """Convex-hull Bernstein enclosure `min_k b_k <= p(x) <= max_k b_k` on `[a, b]` (`RC-G-BERN`)."""
    bc = bernstein_coefficients(power, a, b, degree)
    em = {"lo": min(bc), "hi": max(bc), "p(a)": bc[0], "p(b)": bc[-1]}
    return decide(
        "bernstein-enclosure",
        "RC-G-BERN",
        em,
        [
            ("endpoint a", "p(a)", "==", polynomial_eval(power, a)),
            ("endpoint b", "p(b)", "==", polynomial_eval(power, b)),
            *claims,
        ],
    )


def rational_enclosure(
    num: Sequence[Any],
    den: Sequence[Any],
    a: Any,
    b: Any,
    degree: int | None = None,
    claims: Sequence[tuple[Any, ...]] = (),
) -> Verdict:
    """Rational Bernstein enclosure `N/D in [min bN_k/bD_k, max bN_k/bD_k]` when all `bD_k > 0` (`RATIONAL-CELL`)."""
    n = max(len(num), len(den)) - 1 if degree is None else degree
    bn = bernstein_coefficients(num, a, b, n)
    bd = bernstein_coefficients(den, a, b, n)
    bad = [k for k, v in enumerate(bd) if v <= 0]
    if bad:
        raise Refusal("denominator-bernstein-nonpositive", f"degree {n}: coefficients {bad} <= 0")
    ratios = [x / y for x, y in zip(bn, bd)]
    em = {"lo": min(ratios), "hi": max(ratios), "min_den_coefficient": min(bd), "degree": Fraction(n)}
    return decide(
        "rational-enclosure",
        "RATIONAL-CELL",
        em,
        [("denominator coefficients positive", "min_den_coefficient", ">", 0), *claims],
    )


# =============================================================================
# 2. Certified Component Datasheets & Composition (`entry`, `issue`, `compose`)
# =============================================================================

SCHEMA = "recovered-component-datasheet/v1"
KIND = "datasheet-entry"
GRADES = ("iff", "sufficient", "necessary")
STATE_GRADES = ("exact", "sufficient")
ESTABLISHES = GRADES + ("binding", "refutes")
CONSUMER_KINDS = ("choice", "value", "score-vector", "predicate", "interface", "trace")
DECISION_CONSUMERS = ("choice", "value", "predicate")
GRAINS = ("functional", "architectural-map")
PREMISE_STATUS = ("discharged", "carried", "typed", "open")
REF_TYPES = ("kernel-verdict", "banked-verdict", "lean", "record")
EXTENT_SCHEMA = "atlas-instrument-extent/v1"
EXTENTS = ("point", "net", "law")
TREE_KEYS = ("formal_files", "sections", "registry")
INHABITANTS_SCHEMA = "atlas-instrument-inhabitants/v2"
INHABITANT_CLASSES = ("object", "general", "toy", "thin", "half")
RECOVERED = "AtlasMechanics.Recovered."
EXTENT_CLAIMS = (
    ("every claimed extent is an extent of the table", "extent_claims_unknown", "==", 0),
    ("every theorem claiming an extent is tabled", "extent_claims_untabled", "==", 0),
    ("every theorem claiming an extent reads green", "extent_claims_red", "==", 0),
    ("no claimed extent wider than the table's read", "extent_claims_wider_than_read", "==", 0),
    ("no certificate names a head of a non-green row", "heads_of_nongreen_rows", "==", 0),
    ("every extent claim anchored to the table's tree", "extent_claims_stale", "==", 0),
)
REQUIRED = {
    "": (
        "schema", "id", "authority", "component", "source", "admission", "observable_state",
        "update_law", "future_contract", "premises", "certificates", "arithmetic", "nonclaims", "provenance",
    ),
    "component": ("name", "kind", "grain", "partition", "subject"),
    "source": ("domain", "semantics"),
    "admission": ("grade", "statement", "certificates", "refusal_meaning"),
    "update_law": ("kind", "statement"),
    "future_contract": ("statement", "scope"),
    "arithmetic": ("semantics",),
    "provenance": ("producer", "owner", "date"),
}

COMPOSE_SCHEMA = "recovered-datasheet-composition/v1"
SIDES = ("input", "output")
STARTS = ("ideal", "bridged", "realized")
READS = ("score", "gap")
KEY_ROLES = ("rho_p", "rho_c", "sens", "eps")
PARTS = ("producer", "bridge", "consumer")
CONTAINMENT_KINDS = ("contract-license",)
SEPARABLE = RECOVERED + "bound_of_separable"
RESIDUAL_FROM = RECOVERED + "DefectSimulation.accumulation_from"
RESIDUAL_TRIANGLE = RECOVERED + "DefectSimulation.accumulation_from_triangle"
RESIDUAL_OUTPUT = "BridgeResidual.output_bridge"
FIDELITY_OWNERS = (
    RESIDUAL_FROM,
    RECOVERED + "DefectSimulation.accumulation",
    RECOVERED + "SoundBand.WeightedChain.chain_accumulation",
    RECOVERED + "SoundBand.ChainPass.on_region",
    RECOVERED + "SoundBand.ChainPass.sound",
    RECOVERED + "ModeFidelity.accumulation",
    RECOVERED + "DefectReference.accumulation",
)
JOINT_OWNERS = (
    RECOVERED + "SharedProjectionTransport.original_graph",
    RECOVERED + "SharedProjectionTransport.native_quotient_chart_graph",
    RECOVERED + "SharedProjectionTransport.slab_box_residual_bound",
    RECOVERED + "DecidingComposition.SourceCeiling.joined_centered_native_lower",
)


def _est(establishes: str) -> str:
    if establishes not in ESTABLISHES:
        raise Refusal("unknown-establishes", f"{establishes!r}: one of {ESTABLISHES}")
    return establishes


def ref_verdict(rid: str, v: Verdict, establishes: str, role: str = "") -> dict[str, Any]:
    if not isinstance(v, Verdict):
        raise Refusal("not-a-verdict", f"{rid}: {type(v).__name__}")
    return {
        "id": rid,
        "type": "kernel-verdict",
        "kind": v.kind,
        "theorem": v.theorem,
        "holds": bool(v.holds),
        "establishes": _est(establishes),
        "role": role,
        "predicates": [[p.name, p.lhs, p.op, str(p.rhs), bool(p.holds)] for p in v.predicates],
        "emitted": {k: str(x) for k, x in v.emitted.items()},
    }


def ref_record(rid: str, path: str, sha256: str, role: str = "") -> dict[str, Any]:
    return {
        "id": rid,
        "type": "record",
        "kind": "record",
        "theorem": "",
        "holds": True,
        "establishes": "binding",
        "role": role,
        "record": path,
        "sha256": sha256,
    }


def _anchored(r: Mapping[str, Any]) -> bool:
    t = r.get("type")
    if t == "kernel-verdict":
        return bool(r.get("kind")) and bool(r.get("predicates")) and isinstance(r.get("emitted"), Mapping)
    if t == "banked-verdict":
        return bool(r.get("record")) and len(str(r.get("sha256", ""))) == 64
    if t == "lean":
        return bool(r.get("theorems")) and bool(r.get("commit")) and len(str(r.get("sha256", ""))) == 64
    if t == "record":
        return bool(r.get("record")) and len(str(r.get("sha256", ""))) in (40, 64)
    return False


def _tail(name: Any) -> str:
    return str(name).rsplit(".", 1)[-1]


def canonical(e: Mapping[str, Any]) -> str:
    return json.dumps(
        {k: v for k, v in e.items() if k not in ("id", "validation")},
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
    )


def digest(e: Mapping[str, Any]) -> str:
    return hashlib.sha256(canonical(e).encode("utf-8")).hexdigest()


def part_digest(x: Mapping[str, Any]) -> str:
    return hashlib.sha256(
        json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    ).hexdigest()


def entry(
    *,
    name: str,
    kind: str,
    grain: str,
    partition: str,
    subject: Mapping[str, Any],
    source: Mapping[str, Any],
    admission: Mapping[str, Any],
    observable_state: Sequence[Mapping[str, Any]],
    update_law: Mapping[str, Any],
    future_contract: Mapping[str, Any],
    certificates: Sequence[Mapping[str, Any]],
    arithmetic: Mapping[str, Any],
    nonclaims: Sequence[str],
    provenance: Mapping[str, Any],
    premises: Sequence[Mapping[str, Any]] = (),
    authority: str = "WORKING_DRAFT",
) -> dict[str, Any]:
    e: dict[str, Any] = {
        "schema": SCHEMA,
        "authority": authority,
        "component": {
            "name": name,
            "kind": kind,
            "grain": grain,
            "partition": partition,
            "subject": dict(subject),
        },
        "source": dict(source),
        "admission": dict(admission),
        "observable_state": [dict(r) for r in observable_state],
        "update_law": dict(update_law),
        "future_contract": dict(future_contract),
        "premises": [dict(p) for p in premises],
        "certificates": [dict(c) for c in certificates],
        "arithmetic": dict(arithmetic),
        "nonclaims": list(nonclaims),
        "provenance": dict(provenance),
    }
    e["id"] = f"{name}/{digest(e)[:16]}"
    return e


def _supports(grade: str, refs: Sequence[Mapping[str, Any]]) -> bool:
    est = {r.get("establishes") for r in refs if r.get("holds")}
    if grade in ("iff", "exact"):
        return "iff" in est or {"sufficient", "necessary"} <= est
    if grade in ("sufficient", "exact-sufficient"):
        return bool(est & {"sufficient", "iff"})
    if grade == "necessary":
        return bool(est & {"necessary", "iff"})
    return False


def _extent_table(t: Any) -> dict[str, Any]:
    if not isinstance(t, Mapping):
        raise Refusal("extent-table-malformed", f"{type(t).__name__}: expected mapping")
    bad: list[str] = []
    if t.get("schema") != EXTENT_SCHEMA:
        bad.append(f"schema {t.get('schema')!r} is not {EXTENT_SCHEMA}")
    method = t.get("method") if isinstance(t.get("method"), Mapping) else {}
    order = method.get("order")
    if not (
        isinstance(order, (list, tuple))
        and order
        and all(isinstance(x, str) for x in order)
        and len(set(order)) == len(order)
    ):
        bad.append(f"method.order {order!r} is not a list of distinct extents")
    for k in ("statements", "rows", "tree"):
        if not isinstance(t.get(k), Mapping):
            bad.append(f"{k} is not a mapping")
    if not bad:
        bad += [f"tree.{k} missing" for k in TREE_KEYS if not t["tree"].get(k)]
        bad += [
            f"row {k}: its head is not a list"
            for k, r in t["rows"].items()
            if not isinstance(r, Mapping) or not isinstance(r.get("head"), list)
        ]
        bad += [f"statement {k} is not a mapping" for k, s in t["statements"].items() if not isinstance(s, Mapping)]
    if bad:
        raise Refusal("extent-table-malformed", "; ".join(bad))
    return {
        "order": {x: i for i, x in enumerate(order)},
        "statements": t["statements"],
        "rows": t["rows"],
        "tree": {k: t["tree"][k] for k in TREE_KEYS},
    }


def _extent_reads(
    certs: Sequence[Mapping[str, Any]],
    rows: Sequence[Mapping[str, Any]],
    X: Mapping[str, Any],
    where: list[str],
) -> dict[str, int]:
    order, statements, trows, tree = X["order"], X["statements"], X["rows"], X["tree"]
    heads: dict[str, list[str]] = {}
    for key, row in trows.items():
        for h in row.get("head") or []:
            heads.setdefault(h, []).append(key)
    exact_backed = {i for r in rows if r.get("grade") == "exact" for i in (r.get("certificates") or [])}
    n = dict.fromkeys(
        (
            "extent_claims", "extent_claims_unknown", "extent_claims_untabled", "extent_claims_red",
            "extent_claims_wider_than_read", "extent_claims_stale", "outer_heads_read_two_sided",
            "heads_of_nongreen_rows",
        ),
        0,
    )
    for c in certs:
        if c.get("type") != "lean":
            continue
        cid, ths = c.get("id"), [str(x) for x in (c.get("theorems") or [])]
        est = c.get("establishes")
        outer = sorted({(k, h) for h in ths for k in heads.get(h, []) if trows[k].get("kind") == "outer"})
        if outer and (est in ("iff", "necessary") or cid in exact_backed):
            n["outer_heads_read_two_sided"] += 1
            where.append(f"certificate {cid}: outer head read two-sided")
        red_rows = sorted({k for h in ths for k in heads.get(h, []) if not str(trows[k].get("verdict", "")).startswith("green")})
        if red_rows:
            n["heads_of_nongreen_rows"] += 1
            where.append(f"certificate {cid}: names head of non-green row(s) {red_rows}")
        claimed = c.get("extent")
        if claimed in (None, ""):
            continue
        n["extent_claims"] += 1
        if claimed not in order:
            n["extent_claims_unknown"] += 1
            where.append(f"certificate {cid}: unknown extent {claimed!r}")
        t = c.get("tree") if isinstance(c.get("tree"), Mapping) else {}
        moved = [k for k in TREE_KEYS if t.get(k) != tree[k]]
        if moved:
            n["extent_claims_stale"] += 1
            where.append(f"certificate {cid}: stale tree at {moved}")
        for th in ths:
            st = statements.get(th)
            if st is None:
                n["extent_claims_untabled"] += 1
                where.append(f"certificate {cid}: untabled theorem {th}")
            elif not str(st.get("verdict", "")).startswith("green") or st.get("read") not in order:
                n["extent_claims_red"] += 1
                where.append(f"certificate {cid}: non-green statement {_tail(th)}")
            elif claimed in order and order[claimed] > order[st["read"]]:
                n["extent_claims_wider_than_read"] += 1
                where.append(f"certificate {cid}: {_tail(th)} claimed {claimed}, read {st['read']}")
    return n


def validate(e: Mapping[str, Any], extent: Mapping[str, Any] | None = None) -> Verdict:
    where: list[str] = []
    missing = 0
    for sect, keys in REQUIRED.items():
        node = e if sect == "" else e.get(sect)
        if not isinstance(node, Mapping):
            missing += len(keys)
            where.append(f"{sect or 'entry'}: absent")
            continue
        for k in keys:
            if k not in node or node[k] in (None, "") and not (sect == "admission" and k == "certificates"):
                missing += 1
                where.append(f"{sect or 'entry'}.{k}: missing")
    certs = [c for c in (e.get("certificates") or []) if isinstance(c, Mapping)]
    by_id = {c.get("id"): c for c in certs}
    dup_ids = len(certs) - len(by_id)
    unanchored = sum(int(not _anchored(c) or c.get("type") not in REF_TYPES) for c in certs)
    bad_est = sum(int(c.get("establishes") not in ESTABLISHES) for c in certs)
    one_sided_two = sum(int(c.get("kind") in ONE_SIDED and c.get("establishes") in ("iff", "necessary")) for c in certs)
    failed_backing = sum(int(not c.get("holds") and c.get("establishes") != "refutes") for c in certs)
    sample_backing = sum(
        int(c.get("kind") in EVIDENCE_KINDS and c.get("holds") and c.get("establishes") in GRADES)
        for c in certs
    )
    held_refutes = sum(
        int(c.get("holds") and c.get("establishes") == "refutes" and c.get("type") != "record")
        for c in certs
    )
    unresolved = 0

    def refs(ids: Any, at: str) -> list[Mapping[str, Any]]:
        nonlocal unresolved
        out: list[Mapping[str, Any]] = []
        for i in ids or []:
            if i not in by_id:
                unresolved += 1
                where.append(f"{at}: certificate {i} not declared")
            else:
                out.append(by_id[i])
        return out

    adm = e.get("admission") if isinstance(e.get("admission"), Mapping) else {}
    grade = adm.get("grade")
    grade_known = int(grade in GRADES)
    adm_refs = refs(adm.get("certificates"), "admission")
    adm_supported = int(bool(grade_known) and _supports(str(grade), adm_refs))
    rows = [r for r in (e.get("observable_state") or []) if isinstance(r, Mapping)]
    undeclared = 0
    unsupported_rows = 0
    for i, r in enumerate(rows):
        if not str(r.get("consumer_class", "")).strip() or r.get("consumer_kind") not in CONSUMER_KINDS:
            undeclared += 1
        if r.get("grade") not in STATE_GRADES or not str(r.get("required_state", "")).strip():
            unsupported_rows += 1
        elif not _supports(str(r.get("grade")), refs(r.get("certificates"), f"observable_state[{i}]")):
            unsupported_rows += 1
    declared = len(rows) - undeclared
    comp = e.get("component") if isinstance(e.get("component"), Mapping) else {}
    grain_known = int(comp.get("grain") in GRAINS)
    arch_decision = 0
    if comp.get("grain") == "architectural-map":
        arch_decision = sum(int(r.get("consumer_kind") in DECISION_CONSUMERS) for r in rows)
    for p in e.get("premises") or []:
        if not isinstance(p, Mapping) or p.get("status") not in PREMISE_STATUS or not p.get("statement"):
            missing += 1
    n_non = sum(int(bool(str(x).strip())) for x in (e.get("nonclaims") or []))
    schema_ok = int(e.get("schema") == SCHEMA)
    ext = None
    if extent is not None:
        ext = _extent_reads(certs, rows, _extent_table(extent), where)
        one_sided_two += ext["outer_heads_read_two_sided"]
    em: dict[str, Fraction] = {
        "missing_fields": Fraction(missing),
        "schema_matches": Fraction(schema_ok),
        "consumer_classes": Fraction(declared),
        "undeclared_consumer_rows": Fraction(undeclared),
        "unsupported_state_rows": Fraction(unsupported_rows),
        "admission_grade_known": Fraction(grade_known),
        "admission_supported": Fraction(adm_supported),
        "one_sided_read_two_sided": Fraction(one_sided_two),
        "failed_certificates_backing": Fraction(failed_backing),
        "samples_backing": Fraction(sample_backing),
        "holding_certificates_cited_as_refuting": Fraction(held_refutes),
        "unanchored_certificates": Fraction(unanchored),
        "unknown_establishes": Fraction(bad_est),
        "duplicate_certificate_ids": Fraction(dup_ids),
        "unresolved_references": Fraction(unresolved),
        "grain_known": Fraction(grain_known),
        "architectural_decision_claims": Fraction(arch_decision),
        "nonclaims": Fraction(n_non),
        "certificates": Fraction(len(certs)),
    }
    claims: list[tuple[Any, ...]] = [
        ("every required field present", "missing_fields", "==", 0),
        ("the schema is this format's", "schema_matches", "==", 1),
        ("at least one declared consumer class", "consumer_classes", ">=", 1),
        ("every observable-state row names its consumer class", "undeclared_consumer_rows", "==", 0),
        ("every observable-state row's grade supported", "unsupported_state_rows", "==", 0),
        ("the admission grade is iff, sufficient or necessary", "admission_grade_known", "==", 1),
        ("the admission grade is supported by holding certificates", "admission_supported", "==", 1),
        ("no one-sided certificate read as two-sided", "one_sided_read_two_sided", "==", 0),
        ("no failed certificate backs a positive claim", "failed_certificates_backing", "==", 0),
        ("no holding sample backs a positive claim", "samples_backing", "==", 0),
        ("no holding verdict cited as a refutation", "holding_certificates_cited_as_refuting", "==", 0),
        ("every certificate anchored", "unanchored_certificates", "==", 0),
        ("every certificate says what it establishes", "unknown_establishes", "==", 0),
        ("certificate ids unique", "duplicate_certificate_ids", "==", 0),
        ("every certificate reference resolved", "unresolved_references", "==", 0),
        ("the grain is functional or architectural-map", "grain_known", "==", 1),
        ("no decision consumer on an architectural-map component", "architectural_decision_claims", "==", 0),
        ("at least one nonclaim", "nonclaims", ">=", 1),
    ]
    if ext is not None:
        em.update({k: Fraction(v) for k, v in ext.items()})
        claims += list(EXTENT_CLAIMS)
    return decide(KIND, f"datasheet entry {e.get('id', '?')}", em, claims, notes="; ".join(where))


def issue(e: Mapping[str, Any], extent: Mapping[str, Any] | None = None) -> dict[str, Any]:
    v = validate(e, extent=extent)
    if not v.holds:
        bad = [p.name for p in v.predicates if not p.holds]
        raise Refusal("datasheet-refused", f"{e.get('id', '?')}: {bad}; {v.notes}")
    out = dict(e)
    out["validation"] = {
        "kind": v.kind,
        "holds": True,
        "digest": digest(e),
        "emitted": {k: str(x) for k, x in v.emitted.items()},
    }
    if extent is not None:
        out["validation"]["extent_tree"] = dict(_extent_table(extent)["tree"])
    return out


def ref_containment(
    rid: str,
    v: Verdict,
    port: Mapping[str, Any],
    interface: Mapping[str, Any],
    start: str = "ideal",
    establishes: str = "sufficient",
    role: str = "",
) -> dict[str, Any]:
    if start not in STARTS:
        raise Refusal("unknown-start", f"{start!r}: one of {STARTS}")
    r = ref_verdict(rid, v, establishes, role or f"containment of the {start} start")
    r["binds"] = {"port": part_digest(port), "interface": part_digest(interface), "start": start}
    return r


def bridge(
    bid: str,
    side: str,
    port: Mapping[str, Any],
    interface: Mapping[str, Any],
    certificates: Sequence[Mapping[str, Any]],
    keys: Mapping[str, Any] | None = None,
    decision: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    b: dict[str, Any] = {
        "side": side,
        "port": dict(port),
        "interface": dict(interface),
        "certificates": [dict(c) if isinstance(c, Mapping) else c for c in certificates],
    }
    if keys is not None:
        b["keys"] = {k: list(v) for k, v in dict(keys).items()}
    if decision is not None:
        b["decision"] = dict(decision)
    b["id"] = f"{bid}/{digest(b)[:16]}"
    return b


def _refuse(contract: str, detail: str) -> None:
    raise Refusal("composition-refused", f"{contract}: {detail}")


def _holding_lean(certs: Sequence[Mapping[str, Any]]) -> list[Mapping[str, Any]]:
    return [c for c in certs if c.get("type") == "lean" and c.get("holds") and _anchored(c)]


def _cited(certs: Sequence[Mapping[str, Any]], owners: Sequence[str]) -> list[Mapping[str, Any]]:
    return [c for c in _holding_lean(certs) if set(c.get("theorems") or []) & set(owners)]


def _key_value(spec: Any, parts: Mapping[str, list[Mapping[str, Any]]], role: str) -> Fraction:
    if not (isinstance(spec, (list, tuple)) and len(spec) == 3 and spec[0] in PARTS):
        _refuse("residual-keys", f"{role}: {spec!r} is not [part, certificate id, emitted key]")
    part, cid, key = spec
    hit = [c for c in parts[part] if c.get("id") == cid]
    if len(hit) != 1 or not hit[0].get("holds") or not _anchored(hit[0]):
        _refuse("residual-keys", f"{role}: certificate {cid!r} is not one holding, anchored certificate")
    em = hit[0].get("emitted") if isinstance(hit[0].get("emitted"), Mapping) else {}
    if key not in em:
        _refuse("residual-keys", f"{role}: certificate {cid!r} emits no {key!r}")
    try:
        return Fraction(str(em[key]))
    except (ValueError, ZeroDivisionError):
        _refuse("residual-keys", f"{role}: {em[key]!r} is not an exact value")
        return Fraction(0)


def compose(
    producer: Mapping[str, Any],
    consumer: Mapping[str, Any],
    bridge_spec: Mapping[str, Any],
    *,
    extent: Mapping[str, Any] | None = None,
    exact: bool = False,
    name: str = "",
    date: str = "",
    made_by: str = "arche_dynamics.enclosures.compose",
) -> dict[str, Any]:
    P, C, B = producer, consumer, bridge_spec
    if not all(isinstance(x, Mapping) for x in (P, C, B)) or not all(
        isinstance(B.get(k), want)
        for k, want in (("id", str), ("port", Mapping), ("interface", Mapping), ("certificates", list))
    ):
        _refuse("bridge", "invalid bridge structure")
    for part, x in (("producer", P), ("bridge", B), ("consumer", C)):
        if not str(x.get("id", "")).endswith("/" + digest(x)[:16]):
            _refuse("plan", f"the {part}'s id {x.get('id')!r} is not its content's digest")
    side = B.get("side")
    if side not in SIDES:
        _refuse("residual-side", f"bridge {B['id']!r} names invalid side {side!r}")
    pc, cc = P.get("component") or {}, C.get("component") or {}
    pn, cn = pc.get("name", "?"), cc.get("name", "?")
    port_d, int_d = part_digest(B["port"]), part_digest(B["interface"])
    if port_d not in {part_digest(r) for r in P.get("observable_state") or []} or int_d != part_digest(C.get("admission") or {}):
        _refuse("ports", f"Incompatible component ports: {pn} -> {cn}")
    pa = P.get("arithmetic") if isinstance(P.get("arithmetic"), Mapping) else {}
    ca = C.get("arithmetic") if isinstance(C.get("arithmetic"), Mapping) else {}
    for k in sorted(set(pa) & set(ca) - {"semantics"}):
        if pa[k] != ca[k]:
            _refuse("policy", f"Incompatible {k} contract")
    certs = [dict(c) for c in B["certificates"] if isinstance(c, Mapping)]
    parts = {
        "producer": [c for c in P.get("certificates") or [] if isinstance(c, Mapping)],
        "bridge": certs,
        "consumer": [c for c in C.get("certificates") or [] if isinstance(c, Mapping)],
    }
    held: dict[str, list[Mapping[str, Any]]] = {s: [] for s in STARTS}
    cover: dict[str, list[Mapping[str, Any]]] = {s: [] for s in STARTS}
    for c in certs:
        if not (
            (c.get("kind") in CONTAINMENT_KINDS and c.get("type") in ("kernel-verdict", "banked-verdict"))
            or (c.get("type") == "lean" and SEPARABLE in (c.get("theorems") or []))
        ):
            continue
        b = c.get("binds") if isinstance(c.get("binds"), Mapping) else {}
        s = b.get("start", "ideal")
        if s in STARTS and c.get("holds") and _anchored(c):
            held[s].append(c)
            if b.get("port") == port_d and b.get("interface") == int_d:
                cover[s].append(c)
    if not cover["ideal"]:
        if held["ideal"]:
            _refuse("port-unbound", f"{len(held['ideal'])} holding containment verdict(s) bind another port/interface")
        _refuse("port-coverage", f"no holding containment verdict covers {pn}'s port by {cn}'s admission")
    ps, cs = str(pa.get("semantics", "")), str(ca.get("semantics", ""))
    keys = B.get("keys") if isinstance(B.get("keys"), Mapping) else None
    if ps == cs:
        sem = ps
    elif (ps == "F_R" and cs.startswith("N:")) or (cs == "F_R" and ps.startswith("N:")):
        sem = "F_R"
    elif _cited(certs, FIDELITY_OWNERS) and keys is not None:
        sem = f"{ps} -> {cs} (crossing bound at {B['id']})"
    else:
        _refuse("dialect", f"incompatible arithmetic semantics {ps!r} -> {cs!r}")
    psub = pc.get("subject") if isinstance(pc.get("subject"), Mapping) else {}
    csub = cc.get("subject") if isinstance(cc.get("subject"), Mapping) else {}
    declared = all(x.get("source") and x.get("box") for x in (psub, csub))
    shared = not declared or (psub.get("source"), psub.get("box")) == (csub.get("source"), csub.get("box"))
    joint = _cited(certs, JOINT_OWNERS)
    if shared and exact and not joint:
        _refuse("shared-original", "exact claim on shared original requires a joint certificate")
    resid = form = None
    if keys is not None:
        val = {r: _key_value(keys.get(r), parts, r) for r in KEY_ROLES}
        if any(v < 0 for v in val.values()):
            _refuse("residual-keys", "negative bound in bridge keys")
        if side == "input":
            start_v = val["rho_p"] + val["eps"]
            resid = val["sens"] * start_v + val["rho_c"]
            form = "sens * (rho_p + eps) + rho_c"
        else:
            resid = val["sens"] * val["rho_p"] + val["rho_c"] + val["eps"]
            form = f"sens * rho_p + rho_c + eps ({RESIDUAL_OUTPUT})"
        second = "bridged" if side == "input" else "realized"
        if not cover[second]:
            _refuse("residual-domain", f"missing containment verdict for {second} start")
    if exact and resid not in (None, 0):
        _refuse("exact", f"exact composition requires zero residual, got {resid}")
    pre = lambda part, i: f"{part}:{i}"
    carried = [dict(c, id=pre(part, c.get("id"))) for part in PARTS for c in parts[part]]
    supports = [pre("bridge", c["id"]) for c in _cited(certs, FIDELITY_OWNERS + JOINT_OWNERS)]
    adm = dict(P.get("admission") or {})
    adm = {
        "grade": adm.get("grade") if exact else "sufficient",
        "statement": f"{adm.get('statement', '')}; and the producer's port inside the consumer's admission ({B['id']})",
        "certificates": [pre("producer", i) for i in adm.get("certificates") or []]
        + [pre("bridge", c["id"]) for c in cover["ideal"]],
        "refusal_meaning": "a refused composition blocks this method; it refutes nothing",
    }
    rows = [
        dict(
            r,
            grade=r.get("grade") if exact else "sufficient",
            certificates=[pre("consumer", i) for i in r.get("certificates") or []] + supports,
        )
        for r in C.get("observable_state") or []
        if isinstance(r, Mapping)
    ]
    premises = [
        dict(p, id=pre(part, p.get("id", i)))
        for part, ent in (("producer", P), ("consumer", C))
        for i, p in enumerate(ent.get("premises") or [])
        if isinstance(p, Mapping)
    ]
    premises.append(
        {
            "id": "compose:coverage",
            "status": "discharged",
            "statement": "producer port inside consumer admission: "
            + ", ".join(pre("bridge", c["id"]) for c in cover["ideal"]),
        }
    )
    future: dict[str, Any] = {
        "statement": f"{(C.get('future_contract') or {}).get('statement', '')} (composed through {B['id']}, {side})",
        "scope": f"{(P.get('future_contract') or {}).get('scope', '')}; then {(C.get('future_contract') or {}).get('scope', '')}",
    }
    if resid is not None:
        future.update(residual=str(resid), residual_form=form)
    plan: dict[str, Any] = {
        "schema": COMPOSE_SCHEMA,
        "parts": [P.get("id"), B["id"], C.get("id")],
        "side": side,
        "semantics": sem,
        "residual": None if resid is None else str(resid),
        "exact": bool(exact),
        "shared_original": bool(shared),
        "joint": bool(joint),
    }
    plan["id"] = "datasheet-composition-" + digest(plan)
    nonclaims = list(
        dict.fromkeys(
            [str(x) for x in (P.get("nonclaims") or []) + (C.get("nonclaims") or [])]
            + ["a composition restates its parts' and bridge's certificates; it certifies nothing on its own"]
        )
    )
    e = entry(
        name=name or f"composition/{pn}+{cn}",
        kind="composition",
        grain="architectural-map" if pc.get("grain") == cc.get("grain") == "architectural-map" else "functional",
        partition=f"{pc.get('partition', '')} -> {cc.get('partition', '')}",
        subject=dict(psub) if psub == csub else {"producer": dict(psub), "consumer": dict(csub)},
        source={"domain": (P.get("source") or {}).get("domain", ""), "semantics": sem},
        admission=adm,
        observable_state=rows,
        update_law={
            "kind": "composition",
            "side": side,
            "statement": f"{(P.get('update_law') or {}).get('statement', '')} -> [{B['id']}] -> {(C.get('update_law') or {}).get('statement', '')}",
        },
        future_contract=future,
        certificates=carried,
        arithmetic={"semantics": sem},
        nonclaims=nonclaims,
        premises=premises,
        authority=P.get("authority") if P.get("authority") == C.get("authority") else "WORKING_DRAFT",
        provenance={
            "producer": made_by,
            "owner": "arche_dynamics.enclosures",
            "date": date or max(str((x.get("provenance") or {}).get("date", "")) for x in (P, C)),
            "parents": [P.get("id"), B["id"], C.get("id")],
            "plan": plan,
        },
    )
    return issue(e, extent=extent)


def validate_composition(
    e: Mapping[str, Any],
    producer: Mapping[str, Any],
    consumer: Mapping[str, Any],
    bridge_spec: Mapping[str, Any],
    **kw: Any,
) -> dict[str, Any]:
    fresh = compose(producer, consumer, bridge_spec, **kw)
    if fresh != dict(e):
        _refuse("plan", "Composition identity, provenance, or interface differs")
    return fresh


# =============================================================================
# 3. Simplicial Eckmann-Hodge Betti & Map-vs-Territory Nerve Discrepancy
# =============================================================================

def _boundary_matrix(lower: list[tuple[int, ...]], upper: list[tuple[int, ...]]) -> np.ndarray:
    """Oriented simplicial boundary matrix `B_k : C_k -> C_{k-1}`."""
    if not lower or not upper:
        return np.zeros((len(lower), len(upper)), dtype=np.float64)
    idx = {s: i for i, s in enumerate(lower)}
    B = np.zeros((len(lower), len(upper)), dtype=np.float64)
    for col, sigma in enumerate(upper):
        for pos in range(len(sigma)):
            face = sigma[:pos] + sigma[pos + 1 :]
            B[idx[face], col] = 1.0 if (pos % 2 == 0) else -1.0
    return B


def compute_simplicial_hodge_betti(
    vertices: Sequence[int],
    edges: Sequence[tuple[int, int]],
    triangles: Sequence[tuple[int, int, int]],
    tol: float = 1e-9,
) -> dict[str, Any]:
    """Compute exact Eckmann-Hodge Laplacians `L_0, L_1, L_2` and Betti numbers `(beta_0, beta_1, beta_2)`."""
    v0 = [(int(v),) for v in sorted(set(vertices))]
    v1 = sorted({(min(int(a), int(b)), max(int(a), int(b))) for a, b in edges})
    v2 = sorted({tuple(sorted((int(a), int(b), int(c)))) for a, b, c in triangles})
    B1 = _boundary_matrix(v0, v1)
    B2 = _boundary_matrix(v1, v2)

    L0 = B1 @ B1.T if v0 else np.zeros((0, 0))
    L1 = (B1.T @ B1) + (B2 @ B2.T) if v1 else np.zeros((0, 0))
    L2 = B2.T @ B2 if v2 else np.zeros((0, 0))

    def _nullity(M: np.ndarray) -> int:
        if M.shape[0] == 0:
            return 0
        evals = np.linalg.eigvalsh(0.5 * (M + M.T))
        return int(np.sum(np.abs(evals) < tol))

    b0, b1, b2 = _nullity(L0), _nullity(L1), _nullity(L2)
    chi_fvec = len(v0) - len(v1) + len(v2)
    chi_betti = b0 - b1 + b2
    chain_err = float(np.max(np.abs(B1 @ B2))) if (v0 and v2) else 0.0
    return {
        "f_vec": (len(v0), len(v1), len(v2)),
        "betti": (b0, b1, b2),
        "euler_fvec": chi_fvec,
        "euler_betti": chi_betti,
        "euler_poincare_match": chi_fvec == chi_betti,
        "chain_complex_err": chain_err,
    }


def _complex_sets(
    verts: Sequence[int],
    edges: Sequence[tuple[int, int]],
    tris: Sequence[tuple[int, int, int]],
) -> set[tuple[int, ...]]:
    s: set[tuple[int, ...]] = {(int(v),) for v in verts}
    for u, v in edges:
        s.add(tuple(sorted((int(u), int(v)))))
    for a, b, c in tris:
        s.add(tuple(sorted((int(a), int(b), int(c)))))
    return s


def audit_map_vs_territory_nerve(
    verts: Sequence[int],
    map_edges: Sequence[tuple[int, int]],
    map_tris: Sequence[tuple[int, int, int]],
    terr_edges: Sequence[tuple[int, int]],
    terr_tris: Sequence[tuple[int, int, int]],
) -> dict[str, Any]:
    """Decompose map-vs-territory discrepancy into phantom closures and blind spots + L1 Betti budget."""
    k_map = _complex_sets(verts, map_edges, map_tris)
    k_terr = _complex_sets(verts, terr_edges, terr_tris)
    phantom = sorted(k_map - k_terr)
    blind_spots = sorted(k_terr - k_map)

    b_map = compute_simplicial_hodge_betti(verts, map_edges, map_tris)
    b_terr = compute_simplicial_hodge_betti(verts, terr_edges, terr_tris)
    betti_l1 = sum(abs(a - b) for a, b in zip(b_map["betti"], b_terr["betti"]))
    total_sym_diff = len(phantom) + len(blind_spots)
    return {
        "exact_correspondence": total_sym_diff == 0,
        "phantom_silent_closures": phantom,
        "blind_spots": blind_spots,
        "betti_map": b_map["betti"],
        "betti_terr": b_terr["betti"],
        "betti_l1_distance": betti_l1,
        "simplex_discrepancy_total": total_sym_diff,
        "betti_edit_budget_holds": betti_l1 <= total_sym_diff,
    }


# =============================================================================
# 4. Stabilized Horizon Quotient Tower & Hoel CE 2.0 Multiscale Certifier
# =============================================================================

def compute_horizon_quotient_tower(
    states: Sequence[Hashable],
    step: Callable[[Hashable], Hashable],
    obs: Callable[[Hashable], Hashable],
    max_horizon: int = 16,
) -> dict[str, Any]:
    """Compute exact partition refinement `E_1 >= E_2 >= ...` until stabilization `E_n == E_{n+1}`."""
    def _sig(s: Hashable, h: int) -> tuple[Hashable, ...]:
        out: list[Hashable] = []
        cur = s
        for _ in range(h):
            out.append(obs(cur))
            cur = step(cur)
        return tuple(out)

    partitions: list[list[frozenset[Hashable]]] = []
    stabilized_at: int | None = None
    prev_part: list[frozenset[Hashable]] | None = None
    for h in range(1, max_horizon + 1):
        buckets: dict[tuple[Hashable, ...], list[Hashable]] = {}
        for s in states:
            buckets.setdefault(_sig(s, h), []).append(s)
        part = sorted((frozenset(b) for b in buckets.values()), key=lambda fs: sorted(str(x) for x in fs))
        partitions.append(part)
        if prev_part is not None and part == prev_part and stabilized_at is None:
            stabilized_at = h - 1
            break
        prev_part = part

    final_part = partitions[-1]
    class_of = {s: idx for idx, blk in enumerate(final_part) for s in blk}
    is_bisim = all(
        class_of[step(x)] == class_of[step(y)]
        for blk in final_part
        for x in blk
        for y in blk
    )
    return {
        "n_classes_by_horizon": [len(p) for p in partitions],
        "stabilized_at": stabilized_at,
        "is_forward_bisimulation": is_bisim,
    }


def _shannon_bits(p: np.ndarray) -> float:
    p_pos = p[p > 1e-30]
    val = float(-np.sum(p_pos * np.log2(p_pos)))
    return 0.0 if abs(val) < 1e-15 else val


def _hoel_single_scale(P: np.ndarray) -> dict[str, float]:
    n = P.shape[0]
    if n < 2:
        raise ValueError("TPM must have at least 2 states for Hoel CE 2.0 normalization")
    log2_n = math.log2(float(n))
    mean_row_h = float(np.mean([_shannon_bits(P[i]) for i in range(n)]))
    p_eff = np.mean(P, axis=0)
    h_eff = _shannon_bits(p_eff)
    det = 1.0 - mean_row_h / log2_n
    deg = 1.0 - h_eff / log2_n
    cp = det - deg
    ei = h_eff - mean_row_h
    return {"n_states": int(n), "Det": det, "Deg": deg, "CP": cp, "EI_bits": ei}


def _coarsen_tpm(P_micro: np.ndarray, partition: Sequence[Sequence[int]]) -> tuple[np.ndarray, float, float]:
    n = P_micro.shape[0]
    m = len(partition)
    covered = sorted(idx for blk in partition for idx in blk)
    if covered != list(range(n)):
        raise ValueError("partition must form an exact disjoint cover of 0..n-1")
    P_macro = np.zeros((m, m), dtype=np.float64)
    block_max_tvs: list[float] = []
    for I, blk in enumerate(partition):
        if len(blk) == 0:
            raise ValueError("partition blocks must be nonempty")
        induced = np.zeros((len(blk), m), dtype=np.float64)
        for idx_i, micro_i in enumerate(blk):
            for J, dst_blk in enumerate(partition):
                induced[idx_i, J] = float(np.sum(P_micro[micro_i, dst_blk]))
        P_macro[I] = np.mean(induced, axis=0)
        max_tv = 0.0
        for a in range(len(blk)):
            for b in range(a + 1, len(blk)):
                tv = 0.5 * float(np.sum(np.abs(induced[a] - induced[b])))
                if tv > max_tv:
                    max_tv = tv
        block_max_tvs.append(max_tv)
    return P_macro, float(np.mean(block_max_tvs)), float(np.max(block_max_tvs))


def certify_hoel_ce2_multiscale(
    T_micro: np.ndarray,
    partitions: Sequence[tuple[str, Sequence[Sequence[int]]]] | Sequence[Sequence[Sequence[int]]],
    *,
    lumpability_tol: float = 0.25,
) -> dict[str, Any]:
    """Certify exact Hoel Causal Emergence 2.0 multiscale apportionment & lumpability mirage flags."""
    P0 = np.asarray(T_micro, dtype=np.float64)
    if P0.ndim != 2 or P0.shape[0] != P0.shape[1] or P0.shape[0] < 2:
        raise ValueError(f"T_micro must be square (n >= 2), got {P0.shape}")
    if bool(np.any(P0 < -1e-12)):
        raise ValueError("T_micro entries must be nonnegative")
    row_sums = np.sum(P0, axis=1)
    if float(np.max(np.abs(row_sums - 1.0))) > 1e-6:
        raise ValueError("T_micro rows must sum to 1")
    P0 = np.clip(P0, 0.0, None)
    P0 = P0 / np.sum(P0, axis=1, keepdims=True)

    m0 = _hoel_single_scale(P0)
    scales: list[dict[str, Any]] = [
        {
            "name": "micro",
            **m0,
            "delta_CP": 0.0,
            "CMD_TV_mean": 0.0,
            "CMD_TV_max": 0.0,
            "is_mirage": False,
        }
    ]
    running_max = m0["CP"]
    raw_apportionment: list[float] = [max(0.0, m0["CP"])]

    for idx, item in enumerate(partitions, start=1):
        if isinstance(item, tuple) and len(item) == 2 and isinstance(item[0], str):
            sname, part = item[0], item[1]
        else:
            sname, part = f"scale_{idx}", item  # type: ignore[assignment]
        P_c, cmd_mean, cmd_max = _coarsen_tpm(P0, part)
        mc = _hoel_single_scale(P_c)
        dcp = max(0.0, mc["CP"] - running_max)
        running_max = max(running_max, mc["CP"])
        raw_apportionment.append(dcp)
        scales.append(
            {
                "name": sname,
                **mc,
                "delta_CP": dcp,
                "CMD_TV_mean": cmd_mean,
                "CMD_TV_max": cmd_max,
                "is_mirage": bool(cmd_max > lumpability_tol),
            }
        )

    delta_cp_total = float(sum(raw_apportionment[1:]))
    cp_max = float(max(s["CP"] for s in scales))
    cons_err = abs((m0["CP"] + delta_cp_total) - cp_max)

    denom = float(sum(raw_apportionment))
    if denom > 1e-30:
        weights = np.array(raw_apportionment, dtype=np.float64) / denom
        ec_bits = _shannon_bits(weights)
    else:
        weights = np.zeros(len(raw_apportionment), dtype=np.float64)
        ec_bits = 0.0
    ec_nats = ec_bits * math.log(2.0)

    return {
        "scales": scales,
        "CP_micro": m0["CP"],
        "CP_max": cp_max,
        "delta_CP_total": delta_cp_total,
        "conservation_err": cons_err,
        "apportionment_weights": [float(w) for w in weights],
        "EC_bits": ec_bits,
        "EC_nats": ec_nats,
    }


__all__ = [
    "CLASSIFICATION",
    "EVIDENCE_KINDS",
    "KINDS",
    "ONE_SIDED",
    "Predicate",
    "Refusal",
    "Verdict",
    "audit_map_vs_territory_nerve",
    "bernstein_coefficients",
    "bridge",
    "canonical",
    "certify_hoel_ce2_multiscale",
    "compose",
    "compute_horizon_quotient_tower",
    "compute_simplicial_hodge_betti",
    "decide",
    "digest",
    "entry",
    "exact_identity",
    "issue",
    "part_digest",
    "polynomial_enclosure",
    "polynomial_eval",
    "q",
    "qvec",
    "rational_enclosure",
    "ref_containment",
    "ref_record",
    "ref_verdict",
    "validate",
    "validate_composition",
]
