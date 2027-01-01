"""AST + runtime sys.modules audit verifying zero undeclared imports in arche_dynamics."""
from __future__ import annotations

import ast
import importlib
from pathlib import Path
import sys
import unittest

import arche_dynamics as arche

ALLOWED_THIRD_PARTY = frozenset({"numpy"})
ALLOWED_OPTIONAL_CUDA = frozenset({"cupy"})
FORBIDDEN_RUNTIME_MODULES = frozenset(
    {
        "torch",
        "scipy",
        "sympy",
        "lightgbm",
        "theia",
        "atlas_tools",
        "contract",
        "physis",
        "relic",
        "relic2",
    }
)


class TestNoUndeclaredImports(unittest.TestCase):
    def test_ast_imports_strictly_stdlib_plus_numpy(self) -> None:
        pkg_dir = Path(arche.__file__).resolve().parent
        py_files = sorted(pkg_dir.rglob("*.py"))
        self.assertGreaterEqual(len(py_files), 10)
        stdlib = sys.stdlib_module_names
        for pyf in py_files:
            tree = ast.parse(pyf.read_text(encoding="utf-8"), filename=str(pyf))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        allowed = stdlib | ALLOWED_THIRD_PARTY | {"arche_dynamics"}
                        if pyf.name == "cuda_stepper.py":
                            allowed = allowed | ALLOWED_OPTIONAL_CUDA
                        self.assertIn(top, allowed, f"Undeclared import {top!r} in {pyf.name}")
                elif isinstance(node, ast.ImportFrom):
                    if node.level == 0 and node.module:
                        top = node.module.split(".")[0]
                        allowed = stdlib | ALLOWED_THIRD_PARTY | {"arche_dynamics"}
                        if pyf.name == "cuda_stepper.py":
                            allowed = allowed | ALLOWED_OPTIONAL_CUDA
                        self.assertIn(top, allowed, f"Undeclared from-import {top!r} in {pyf.name}")

    def test_runtime_sys_modules_clean(self) -> None:
        for mod_name in (
            "arche_dynamics",
            "arche_dynamics.schema",
            "arche_dynamics.readout",
            "arche_dynamics.physics",
            "arche_dynamics.lifters",
            "arche_dynamics.quotient",
            "arche_dynamics.phase_and_semiconjugacy",
            "arche_dynamics.enclosures",
            "arche_dynamics.verify",
        ):
            importlib.import_module(mod_name)
        loaded_tops = {m.split(".")[0] for m in sys.modules}
        leaked = loaded_tops & FORBIDDEN_RUNTIME_MODULES
        self.assertEqual(leaked, set(), f"Forbidden modules loaded at runtime: {sorted(leaked)}")


if __name__ == "__main__":
    unittest.main()
