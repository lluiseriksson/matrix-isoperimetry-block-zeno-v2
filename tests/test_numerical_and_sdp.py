"""Pytest suite for deterministic numerical regressions and Watrous diamond-norm certificates."""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "python"))

import numerical_and_figures as nf


def test_tetrahedral_twirl_watrous_zero_gap() -> None:
    res = nf.tetrahedral_twirl_analysis()
    assert res["max_watrous_duality_gap"] < 1e-13
    assert abs(res["loglog_slope"] + 1.0) < 0.02


def test_random_qudit_and_multiblock_regressions() -> None:
    res = nf.random_qudit_and_multiblock_regressions(seed=20260810)
    assert res["single_block_cases"] >= 600
    assert res["multiblock_cases"] == 200
    assert res["max_multiblock_witness_err"] < 1e-11
