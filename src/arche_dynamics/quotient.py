"""arche_dynamics.quotient -- Exact Graph-Lumpability & Chart-Gluing Quotient Facade.

Provides domain-blind exact compression, equitability, CEGAR splitting, Hoel CE 2.0 emergence,
chart-gluing datasheets, reciprocal Koopman eigenfunctions, and Kadanoff RG auditing.

Strictly Python stdlib + NumPy (`-B -O`-safe; fails closed via `arche_check` / `ArcheRefusal`).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Literal

from ._quotient_gluing import (
    audit_cascaded_dark_horizon_and_control_orthogonality,
    audit_kadanoff_rg_block_lumpability,
    audit_origin_order1_jacobian_and_strong_loops,
    audit_reciprocal_koopman_eigenfunction,
    compose_circuit_chart_datasheets,
    enclose_circuit_chart_rational,
    issue_circuit_chart_datasheet,
    verify_circuit_chart_gluing,
)
from ._quotient_lumpability import (
    audit_clone_collapse_and_equitability,
    audit_episode_order_commutator_curl,
    audit_incidence_binding_coverage,
    audit_syntactic_vs_differential_liveness,
    build_equivariant_block_incidence,
    build_mirror_equivariant_covering_incidence,
    cegar_split_macro_partition,
    certify_circuit_macro_emergence,
    compute_shunt_contracted_perturbation_bound,
)
from .schema import ArcheRefusal, arche_check, coerce_circuit


@dataclass(frozen=True)
class QuotientReport:
    """Unified summary envelope returned by `quotient_dispatch`."""

    pillar: str
    mode: str
    payload: dict[str, Any]


def quotient_dispatch(
    target: Any,
    *,
    mode: Literal["auto", "lumpability", "gluing"] = "auto",
    **kwargs: Any,
) -> QuotientReport:
    """Dispatch an exact graph-lumpability or chart-gluing quotient audit on an `ArcheHypergraph`."""
    arche_check(
        mode in ("auto", "lumpability", "gluing"),
        "QUOTIENT-MODE",
        f"Unsupported quotient mode={mode!r}; expected one of ('auto', 'lumpability', 'gluing')",
    )

    if mode == "gluing":
        csr = coerce_circuit(target)
        return QuotientReport(
            pillar="chart_gluing",
            mode="gluing",
            payload=audit_origin_order1_jacobian_and_strong_loops(csr, **kwargs),
        )

    if mode in ("lumpability", "auto"):
        csr = coerce_circuit(target)
        col_groups = kwargs.get("column_groups")
        if col_groups is None and csr.n_coords >= 2:
            col_groups = [[i] for i in range(csr.n_coords)]
        clone_out = (
            audit_clone_collapse_and_equitability(csr, col_groups)
            if col_groups is not None and len(col_groups) >= 2
            else None
        )
        return QuotientReport(
            pillar="graph_lumpability",
            mode="lumpability",
            payload={
                "clone_collapse": clone_out,
                "liveness": audit_syntactic_vs_differential_liveness(csr),
                "origin_jacobian": audit_origin_order1_jacobian_and_strong_loops(csr),
            },
        )

    raise ArcheRefusal(f"ARCHE[QUOTIENT-DISPATCH]: Unsupported target type {type(target).__name__}")


__all__ = [
    "QuotientReport",
    "audit_cascaded_dark_horizon_and_control_orthogonality",
    "audit_clone_collapse_and_equitability",
    "audit_episode_order_commutator_curl",
    "audit_incidence_binding_coverage",
    "audit_kadanoff_rg_block_lumpability",
    "audit_origin_order1_jacobian_and_strong_loops",
    "audit_reciprocal_koopman_eigenfunction",
    "audit_syntactic_vs_differential_liveness",
    "build_equivariant_block_incidence",
    "build_mirror_equivariant_covering_incidence",
    "cegar_split_macro_partition",
    "certify_circuit_macro_emergence",
    "compose_circuit_chart_datasheets",
    "compute_shunt_contracted_perturbation_bound",
    "enclose_circuit_chart_rational",
    "issue_circuit_chart_datasheet",
    "quotient_dispatch",
    "verify_circuit_chart_gluing",
]
