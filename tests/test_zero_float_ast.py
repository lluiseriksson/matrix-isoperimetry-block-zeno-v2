"""AST zero-float audit for python/verify_exact.py and zero-viXra invariant check."""

from __future__ import annotations

import ast
import re
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
VERIFY_EXACT = REPO_ROOT / "python" / "verify_exact.py"


def test_verify_exact_zero_float_ast() -> None:
    source = VERIFY_EXACT.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(VERIFY_EXACT))

    forbidden_modules = {"numpy", "scipy", "math", "cmath", "random", "matplotlib", "cvxpy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(
                f"Floating-point literal {node.value!r} forbidden at line {node.lineno}"
            )
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "eval", "exec"}:
                raise AssertionError(
                    f"Forbidden call {node.func.id}() at line {node.lineno}"
                )
            if isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "N"}:
                raise AssertionError(
                    f"Forbidden floating-point evaluation .{node.func.attr}() at line {node.lineno}"
                )
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in forbidden_modules:
                    raise AssertionError(f"Forbidden import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            top = node.module.split(".")[0]
            if top in forbidden_modules:
                raise AssertionError(f"Forbidden import from {node.module} at line {node.lineno}")


def test_zero_vixra_across_repository() -> None:
    text_exts = {".tex", ".bib", ".md", ".txt", ".json", ".lean", ".py", ".cff", ".yml", ".yaml"}
    hits = []
    for path in sorted(REPO_ROOT.rglob("*")):
        if not path.is_file():
            continue
        if ".git" in path.parts or "__pycache__" in path.parts or ".pytest_cache" in path.parts:
            continue
        if path.name == "test_zero_float_ast.py":
            continue
        if path.suffix.lower() in text_exts:
            content = path.read_text(encoding="utf-8", errors="ignore")
            if re.search(r"vi" + r"xra", content, re.I):
                hits.append(str(path.relative_to(REPO_ROOT)))
    assert not hits, f"Forbidden archive reference found in: {hits}"
