/-
  AuditAxioms.lean
  Axiom audit for all core theorems in the standalone Lean 4.36.0 formalization.
  Every theorem must depend ONLY on standard Lean axioms (propext, Quot.sound, Classical.choice)
  with ZERO sorryAx, ZERO Lean.ofReduceBool / native_decide, and ZERO custom axioms.
-/
import ExactComplex
import SymplecticPolygon
import InversionCovariance
import MatrixAlgebra
import ExactWitnesses

#print axioms BlockZeno.cauchy_schwarz_complex
#print axioms BlockZeno.symplectic_triangle_isoperimetry
#print axioms BlockZeno.closed_quad_symplectic_sum
#print axioms BlockZeno.curvature_mean_zero_all_m
#print axioms BlockZeno.curvature_frame_covariance_all_m
#print axioms BlockZeno.Mat.frame_dirichlet_form
#print axioms BlockZeno.Mat.frame_dirichlet_zero_iff
#print axioms BlockZeno.Mat.reversal_negates_twoHgeo
#print axioms BlockZeno.Mat.sign_inversion_preserves_twoHgeo
#print axioms BlockZeno.Mat.balance_closure_append
#print axioms BlockZeno.Mat.balance_closure_prepend
#print axioms BlockZeno.Mat.blockOffDiag_comm
#print axioms BlockZeno.Mat.block_symplectic_factor_two
#print axioms BlockZeno.tetra_balanced
#print axioms BlockZeno.tetra_mean_zero_entry
#print axioms BlockZeno.tetra_variance_exact
#print axioms BlockZeno.tetra_Q24_I
#print axioms BlockZeno.tetra_Q24_X
#print axioms BlockZeno.tetra_Q24_Y
#print axioms BlockZeno.tetra_Q24_Z
#print axioms BlockZeno.tetra_fixed_algebra
#print axioms BlockZeno.qutrit_balanced
#print axioms BlockZeno.qutrit_Hgeo_exact
#print axioms BlockZeno.qutrit_saturates_thm51
#print axioms BlockZeno.rank4_balanced
#print axioms BlockZeno.rank4_Hgeo_exact
#print axioms BlockZeno.rank4_saturates_thm51
#print axioms BlockZeno.multiblock_witness_exact
#print axioms BlockZeno.balance_closure_middle_changes_Hgeo
