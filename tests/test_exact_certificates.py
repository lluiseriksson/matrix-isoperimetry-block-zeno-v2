"""Pytest suite for AST-audited exact symbolic certificates."""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "python"))

import verify_exact as ve


def test_thm51_block_commutator() -> None:
    res = ve.verify_thm51_block_commutator()
    assert res["verified"] is True


def test_qutrit_and_rank4_thm51() -> None:
    res = ve.verify_qutrit_and_rank4_thm51()
    assert res["qutrit_S2_sq"] == 16
    assert res["qutrit_bound"] == 16
    assert res["rank4_S2_sq"] == 48
    assert res["rank4_bound"] == 48
    assert res["rank4_int_S2_sq"] == 160


def test_regular_polygon_extremizers() -> None:
    res = ve.verify_regular_polygon_extremizers()
    assert res["checked_pairs"] == 16
    assert res["exact_sharp_all"] is True


def test_tetrahedral_and_covariances() -> None:
    res = ve.verify_tetrahedral_and_covariances()
    assert res["tetra_mean_norm_sq"] == 32
    assert res["tetra_gap"] == "64/3"


def test_multiblock_witness_and_closure() -> None:
    res = ve.verify_multiblock_witness_and_closure()
    assert res["multiblock_osc_A"] == 3
    assert res["multiblock_global_osc"] == 4
    assert res["closure_append_invariant"] is True
    assert res["closure_prepend_invariant"] is True
    assert res["closure_middle_changes_Hgeo"] is True


def test_physical_word_bch_symmetry() -> None:
    res = ve.verify_physical_word_bch_symmetry()
    assert res["order1_vanishes"] is True
    assert res["order3_nonzero_for_raw_word"] is True
    assert res["order3_invariant_under_reversal"] is True
    assert res["order3_flips_under_sign_inversion"] is True
    assert res["sign_symmetrized_pair_cancels_order3"] is True
    assert res["uniform_twirl_cancels_order3_identically"] is True
    assert res["uniform_twirl_order4_equals_Q"] is True
    assert res["uniform_twirl_order5_nonzero"] is True
    assert res["sign_and_order_twirl_cancels_order5"] is True
