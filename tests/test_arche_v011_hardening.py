"""Hardening regression tests for arche-dynamics v0.1.1 (B4 admission, zero-slack bound, B3)."""
from __future__ import annotations

from fractions import Fraction
import unittest

import numpy as np
import arche_dynamics as arche


class TestArcheV011Hardening(unittest.TestCase):
    def setUp(self) -> None:
        inc = [
            [arche.CircuitTerm(1, 8, (0, 0))],
            [arche.CircuitTerm(1, 4, (0,))],
        ]
        self.csr = arche.build_csr_from_incoming(2, inc, sens_idx=[0], mot_idx=[1], name="test_v011")
        self.phys = arche.Physics(self.csr)

    def test_version_is_0_1_1(self) -> None:
        self.assertEqual(arche.__version__, "0.1.6")

    def test_physics_step_f32_rejects_nan_inf_bool_and_bad_shape(self) -> None:
        for bad_z in (
            [float("nan"), 0.0],
            [float("inf"), 0.0],
            [float("-inf"), 0.0],
            [True, False],
            np.array([True, False], dtype=np.bool_),
            np.array([[0.0, 0.0]], dtype=np.float32),
        ):
            with self.assertRaises(arche.ArcheRefusal):
                self.phys.step_f32(bad_z)

        for bad_u in (
            [float("nan"), 0.0],
            [float("inf"), 0.0],
            [True, False],
        ):
            with self.assertRaises(arche.ArcheRefusal):
                self.phys.step_f32([0.0, 0.0], u=bad_u)

        for bad_us in ([float("nan")], [float("inf")], [True]):
            with self.assertRaises(arche.ArcheRefusal):
                self.phys.step_f32([0.0, 0.0], u_sens=bad_us)

    def test_recon_step_f32_and_coerce_exact_fraction_reject_invalid(self) -> None:
        for bad in (True, False, np.bool_(True), float("nan"), float("inf"), ""):
            with self.assertRaises(arche.ArcheRefusal):
                arche.coerce_exact_fraction(bad)
        self.assertEqual(arche.coerce_exact_fraction(2.0 ** -44), Fraction(1, 1 << 44))
        with self.assertRaises(arche.ArcheRefusal):
            arche.recon_step_f32(self.csr, np.array([float("nan"), 0.0], dtype=np.float32))
        with self.assertRaises(arche.ArcheRefusal):
            arche.recon_step_f32(self.csr, np.array([True, False], dtype=np.bool_))

    def test_shunt_contracted_perturbation_bound_exact_zero_slack(self) -> None:
        from arche_dynamics._quotient_lumpability import compute_shunt_contracted_perturbation_bound
        res = compute_shunt_contracted_perturbation_bound(
            self.csr,
            np.array([0.25, 0.5], dtype=np.float32),
            np.array([0.75, 0.25], dtype=np.float32),
            u_sens=[0.5],
        )
        self.assertTrue(res["bound_holds_everywhere"])
        self.assertTrue(res["bound_exact_verified"])


if __name__ == "__main__":
    unittest.main()
