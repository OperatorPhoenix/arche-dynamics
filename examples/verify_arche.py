#!/usr/bin/env python3
"""Standalone 60-second verification example for ARCHĒ (`import arche_dynamics as arche`)."""
from __future__ import annotations

from fractions import Fraction
import json

import numpy as np

import arche_dynamics as arche


def main() -> int:
    # 1. Exact Delta(tau) = 1 + 8*tau saddle-node boundary (`CTS_01a`)
    c0 = arche.critical_load_c_star(Fraction(8, 1), Fraction(0, 1))
    tau_pos = Fraction(1, 32)  # 1 + 8*(1/32) = 5/4 -> use 3/32: 1 + 8*(3/32) = 7/4 -> use 5/32: 9/4 = (3/2)^2
    tau_sq = Fraction(5, 32)
    z_star = arche.fixed_point_z_star(tau_sq)
    c_pos = arche.critical_load_c_star(Fraction(8, 1), tau_sq)
    arche.arche_check(c0 == Fraction(2, 1), "EX-C0", f"Expected c*(8,0)=2, got {c0}")
    arche.arche_check(isinstance(z_star, Fraction) and z_star == Fraction(15, 32), "EX-ZSTAR", f"Unexpected z*={z_star}")
    arche.arche_check(isinstance(c_pos, Fraction) and c_pos < c0, "EX-SHIFT", f"Expected c_pos < 2, got {c_pos}")

    # 2. Exact Fraction + float32 3-channel readout on a 2-node positive-cone latch
    csr = arche.build_csr_from_incoming(
        2,
        [
            [(+1, 8, (0, 0)), (0, 1, (1,))],
            [(+1, 6, (0,))],
        ],
        sens_idx=[0],
        mot_idx=[1],
        name="arche_demo_latch",
    )
    nodup = arche.verify_ol2_nodup(csr, positive_cone=True)
    incoming = arche.csr_to_exact_incoming(csr)
    z0_q = [Fraction(3, 4), Fraction(1, 4)]
    ex = arche.recon_step_exact(incoming, z0_q)
    f32 = arche.recon_step_f32(csr, np.asarray([0.75, 0.25], dtype=np.float32))
    arche.arche_check(ex["max_abs_balance_residual"] == 0, "EX-RES", "Nonzero exact force balance residual")
    max_diff = max(abs(float(ex["z_recon"][i]) - float(f32["z_recon"][i])) for i in range(2))
    arche.arche_check(max_diff < 1e-6, "EX-PARITY", f"Exact vs f32 mismatch {max_diff}")

    # 3. Gain-restored ternary quorum tree latency `T = 2L - 1` (`CTS_12`)
    tree = arche.build_gain_restored_ternary_quorum_tree(merge_depth=2, restore_gain=True, m_e=8)
    expected_latency = arche.quorum_tree_latency(9)
    arche.arche_check(expected_latency == 3, "EX-LAT", f"Expected 2*2-1=3, got {expected_latency}")

    # 4. Arity-compensated unscaled macro quotient (`CTS_13b`)
    macro = [[arche.HyperedgeTerm(+1, 2, (0,))]]
    q_res = arche.verify_arity_compensated_unscaled_macro_quotient_exact(
        m_fiber=2,
        incoming_0=macro,
        r0=[Fraction(1, 2)],
        z_a0_unsynced=[Fraction(1, 4), Fraction(3, 4)],
        d_max=2,
        ticks=4,
    )
    arche.arche_check(q_res["max_unscaled_residual"] == 0, "EX-QUOT", "Nonzero CTS_13b quotient residual")

    summary = {
        "dist": arche.__dist__,
        "version": arche.__version__,
        "pillar": arche.__pillar__,
        "c_star_tau0": str(c0),
        "c_star_tau_5_32": str(c_pos),
        "nodup_verified": nodup["nodup_verified"],
        "exact_vs_f32_max_diff": max_diff,
        "ternary_quorum_9_latency": expected_latency,
        "ternary_quorum_coords": tree["n_coords"],
        "cts13b_max_residual": str(q_res["max_unscaled_residual"]),
        "status": "PASS",
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
