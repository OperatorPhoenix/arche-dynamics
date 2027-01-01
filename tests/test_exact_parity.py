"""Exact Fraction vs IEEE-754 float32 parity, lifters, quotients, and showcase verification tests."""
from __future__ import annotations

from fractions import Fraction
import unittest

import numpy as np

import arche_dynamics as arche
from arche_dynamics import verify as arche_verify


class TestExactParityAndCoreModules(unittest.TestCase):
    def test_exact_vs_f32_readout_and_fast_stepper_parity(self) -> None:
        csr = arche.build_csr_from_incoming(
            3,
            [
                [(+1, 8, (0, 0)), (0, 2, (1,))],
                [(+1, 6, (0,)), (-1, 2, (2,))],
                [(+1, 4, (1, 2))],
            ],
            sens_idx=[0],
            mot_idx=[2],
            name="parity_test",
        )
        incoming = arche.csr_to_exact_incoming(csr)
        z_q = [Fraction(3, 4), Fraction(1, 2), Fraction(1, 4)]
        u_q = [Fraction(1, 8), Fraction(0, 1), Fraction(0, 1)]
        ex = arche.recon_step_exact(incoming, z_q, u_q)
        self.assertEqual(ex["max_abs_balance_residual"], Fraction(0, 1))

        z_f32 = np.asarray([0.75, 0.5, 0.25], dtype=np.float32)
        u_f32 = np.asarray([0.125], dtype=np.float32)
        r32 = arche.recon_step_f32(csr, z_f32, u_f32)
        self.assertLess(r32["max_force_balance_residual"], 1e-6)
        self.assertEqual(r32["max_three_channel_s_err"], 0.0)
        self.assertEqual(r32["max_three_channel_d_err"], 0.0)
        self.assertFalse(r32["non_mutation"]["mutated"])

        for i in range(3):
            self.assertAlmostEqual(float(ex["z_recon"][i]), float(r32["z_recon"][i]), places=6)

        stepper = arche.FastReconStepperF32(csr)
        z_fast = stepper.step(z_f32, stepper.u_full(u_f32))
        n_bad, max_ulp = arche.bitwise_ulp_stats(r32["z_recon"], z_fast)
        self.assertEqual(n_bad, 0)
        self.assertEqual(max_ulp, 0)

    def test_shrink_tau_exact_and_phase_helpers(self) -> None:
        tau = Fraction(1, 16)
        self.assertEqual(arche.shrink_tau_exact(tau, Fraction(1, 32)), Fraction(0, 1))
        self.assertEqual(arche.shrink_tau_exact(tau, Fraction(-1, 32)), Fraction(0, 1))
        self.assertEqual(arche.shrink_tau_exact(tau, Fraction(1, 4)), Fraction(3, 16))
        self.assertEqual(arche.shrink_tau_exact(tau, Fraction(-1, 4)), Fraction(-3, 16))
        self.assertEqual(arche.fixed_point_z_star(Fraction(0, 1)), Fraction(1, 2))
        self.assertEqual(arche.critical_load_c_star(Fraction(8, 1), Fraction(0, 1)), Fraction(2, 1))

    def test_structural_lifters_and_quotient_dispatch(self) -> None:
        ring = arche.phase_ring(3)
        self.assertEqual(ring.n_coords, 3)
        self.assertEqual(arche.quorum_tree_latency(9), 3)
        qt = arche.quorum_tree(9, restore_gain=True)
        self.assertGreater(qt.n_coords, 9)

        rep = arche.quotient_dispatch(ring, mode="lumpability")
        self.assertEqual(rep.pillar, "graph_lumpability")
        rep_g = arche.quotient_dispatch(ring, mode="gluing")
        self.assertEqual(rep_g.pillar, "chart_gluing")

    def test_verify_module_divisive_shunting_and_charge_checks(self) -> None:
        # Fast exact checks from arche_dynamics.verify (pure stdlib)
        res6 = arche_verify.check_6_divisive_shunting_sensor_and_clock()
        self.assertIsInstance(res6, dict)
        res2 = arche_verify.check_2_charge_calculus_and_rest_rule()
        self.assertIsInstance(res2, dict)

    def test_complement_simplex_10000_tick_zero_drift(self) -> None:
        # Complement simplex (0, 1) with fractional rate r = 1/3 over 10,000 float32 ticks
        csr = arche.build_csr_from_incoming(
            2,
            [[(+1, 8, (0, 0)), (0, 1, (1,))], []],
            name="simplex_10k_drift_guard",
        )
        phys = arche.Physics(csr, rates=[Fraction(1, 3), Fraction(1, 3)], complement_pairs=[(0, 1)])
        z = np.asarray([0.7, 0.3], dtype=np.float32)
        for _ in range(10_000):
            z = phys.step_f32(z)
        eps32 = float(np.finfo(np.float32).eps)
        self.assertLessEqual(abs(float(z[0]) + float(z[1]) - 1.0), eps32)
        self.assertGreaterEqual(float(z[0]), 0.0)
        self.assertLessEqual(float(z[0]), 1.0)
        self.assertGreaterEqual(float(z[1]), 0.0)
        self.assertLessEqual(float(z[1]), 1.0)


if __name__ == "__main__":
    unittest.main()
