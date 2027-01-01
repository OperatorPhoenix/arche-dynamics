"""Adversarial invariance tests: OL2 Nodup, -B -O ArcheRefusal, stripped symbols & unit-box bounds."""
from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import unittest

import numpy as np

import arche_dynamics as arche


class TestInvariantsAndAdversaries(unittest.TestCase):
    def test_ol2_nodup_refuses_duplicate_tuple_smuggling(self) -> None:
        # Adversarial regression for demo_blinking_light_memory duplicate (3,3,3) smuggling
        with self.assertRaises(arche.ArcheRefusal) as ctx:
            arche.build_csr_from_incoming(
                4,
                [
                    [],
                    [],
                    [],
                    [(+1, 8, (3, 3, 3)), (+1, 8, (3, 3, 3))],
                ],
            )
        self.assertIn("OL2-NODUP", str(ctx.exception))

        # Permutation-duplicate factors (0, 1) and (1, 0) must also be refused
        with self.assertRaises(arche.ArcheRefusal) as ctx2:
            arche.build_csr_from_incoming(
                2,
                [[(+1, 4, (0, 1)), (+1, 4, (1, 0))], []],
            )
        self.assertIn("OL2-NODUP", str(ctx2.exception))

    def test_arche_check_survives_python_O_and_zero_bare_asserts(self) -> None:
        with self.assertRaises(arche.ArcheRefusal) as ctx:
            arche.arche_check(False, "ADV-CHECK", "must raise even under -O")
        self.assertIn("ADV-CHECK", str(ctx.exception))

        pkg_dir = Path(arche.__file__).resolve().parent
        for pyf in sorted(pkg_dir.rglob("*.py")):
            tree = ast.parse(pyf.read_text(encoding="utf-8"), filename=str(pyf))
            n_assert = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
            self.assertEqual(n_assert, 0, f"Bare assert found in {pyf.name}")

    def test_stripped_symbols_absent_from_arche_dynamics(self) -> None:
        for attr in ("NonNegativeChartManifest", "CostStrainTurnBlock", "SymbolicBDDManager", "TheiaProgramIR"):
            self.assertFalse(hasattr(arche, attr), f"Stripped symbol {attr} leaked onto arche_dynamics")
            self.assertFalse(hasattr(arche.lifters, attr), f"Stripped symbol {attr} leaked onto lifters")
            self.assertFalse(hasattr(arche.quotient, attr), f"Stripped symbol {attr} leaked onto quotient")
        self.assertFalse(hasattr(arche.NonNegativeChartAssembler, "stamp_plastic_routing_sheet"))

    def test_unconditional_strict_unit_box_under_extreme_inputs(self) -> None:
        csr = arche.build_csr_from_incoming(
            2,
            [[(+1, 8, (0, 0)), (-1, 8, (1,))], [(0, 8, (0,)), (+1, 8, (1, 1))]],
            sens_idx=[0, 1],
        )
        incoming = arche.csr_to_exact_incoming(csr)
        ex = arche.recon_step_exact(
            incoming,
            [Fraction(999, 1000), Fraction(-999, 1000)],
            [Fraction(10**6, 1), Fraction(-(10**6), 1)],
        )
        for y in ex["y_target"]:
            self.assertGreater(y, Fraction(-1, 1))
            self.assertLess(y, Fraction(1, 1))
        for z in ex["z_recon"]:
            self.assertGreater(z, Fraction(-1, 1))
            self.assertLess(z, Fraction(1, 1))

    def test_metadata_identity_and_non_mutation(self) -> None:
        self.assertEqual(arche.__dist__, "arche-dynamics")
        self.assertEqual(arche.__version__, "0.1.6")
        self.assertEqual(arche.__pillar__, "ARCHĒ")
        self.assertEqual(arche.__pillar_ascii__, "ARCHE")
        z = np.asarray([0.5, 0.25], dtype=np.float32)
        z_copy = z.copy()
        csr = arche.build_csr_from_incoming(2, [[(+1, 8, (0, 0))], [(+1, 4, (0,))]])
        out = arche.recon_step_f32(csr, z)
        self.assertFalse(out["non_mutation"]["mutated"])
        np.testing.assert_array_equal(z, z_copy)


if __name__ == "__main__":
    unittest.main()
