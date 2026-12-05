# Matrix Isoperimetry and Diffusion from Forgotten Order in Block--Zeno Dynamics (v2)

**Canonical AIRR Record:** <https://airr.science/papers/ARR-2026-2JJFS9HNTT87DAGC/>  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** MIT (code & formalization); CC-BY-4.0 (manuscript)

## Overview

This repository accompanies Version `v2` of *Matrix Isoperimetry and Diffusion from Forgotten Order in Block--Zeno Dynamics* (`ARR-2026-2JJFS9HNTT87DAGC`). It provides:

1. **Standalone Zero-Mathlib Lean 4.36.0 Formalization (`lean/`)**:
   - `ExactComplex.lean`: Exact Gaussian integers $\mathbb{Z}[i]$ and finite-sum algebra.
   - `SymplecticPolygon.lean`: Arbitrary-dimension complex Cauchy--Schwarz, exact $m=3$ arbitrary-dimension Symplectic Polygon Inequality over integer-norm triples in $\mathbb{Z}[i]^D$ (`symplectic_triangle_isoperimetry`), and closed-loop area reductions ($m=3, 4$).
   - `InversionCovariance.lean`: Complete all-$m$ combinatorial proof of **Theorem 8.1** over integer antisymmetric vertex-balanced matrices (`curvature_frame_covariance_all_m` and `curvature_mean_zero_all_m` over $S_m$).
   - `MatrixAlgebra.lean`: Exact $d \times d$ matrix algebra over $\mathbb{Z}[i]$, reversal antisymmetry, sign-inversion symmetry, endpoint balance closure (`balance_closure_append`, `balance_closure_prepend`), exact Theorem 5.1 factor-of-2 block commutator (`block_symplectic_factor_two`), and Theorem 10.1 Dirichlet form (`frame_dirichlet_form`).
   - `ExactWitnesses.lean`: Kernel-checked exact witnesses for the tetrahedral Pauli architecture (24 permutations, $\mathbb{E}\|H_\sigma\|_2^2 = 32$, primitive $\mathrm{Fix}(Q) = \mathbb{C} I$, gap $64/3$), qutrit & rank-4 Theorem 5.1 saturation, multi-block witness separation $\mathrm{osc}_{\mathcal{A}}(F) = 3 < 4$, and interior-insertion balance-closure counterexample.
   - `AuditAxioms.lean`: Axiom audit confirming zero `sorryAx`, zero `native_decide`, and zero custom axioms across all 29 main theorems.

2. **AST-Audited Zero-Float Exact Symbolic Verifier (`python/verify_exact.py`)**:
   - Enforced by `tests/test_zero_float_ast.py` to contain zero floating-point literals, zero `float()` calls, and zero `numpy`/`scipy` imports.
   - Certifies Theorem 5.1 block commutator, qutrit & rank-4 saturation, regular polygon extremizers ($m \in \{3,4,6,8\}, d \in \{2,3,4,5\}$), exact $1/12$ covariance across tetrahedral, qutrit ($m=4,5$), and multi-block ($\mathbb{C}^2 \oplus \mathbb{C}^3$) families, exact closed-form depolarizing eigenvalue $\lambda_\Phi(s) = \frac{1+2\cos(8\sqrt{s})}{3}$, multi-block witness separation, and Proposition 9.2 uniform-$S_m$ cubic cancellation + sign-twirl order-5 cancellation.

3. **Deterministic Watrous Primal--Dual Diamond-Norm Replay & Figure Generator (`python/numerical_and_figures.py`)**:
   - Verifies $\|\Phi_{t/n}^n - e^{tQ}\|_\diamond$ via zero-duality-gap ($< 5 \times 10^{-15}$) Watrous primal--dual Choi-matrix bounds, runs $612 + 200$ seeded random qudit & multi-block regressions (`seed=20260810`), and generates vector PDF Figure 1 (`paper/figures/fig1_overview.pdf`).

## Reproducing All Checks

```bash
# 1. Standalone Lean 4.36.0 build + axiom audit
cd lean
export LEAN_PATH=.
lean -DwarningAsError=true -o ExactComplex.olean ExactComplex.lean
lean -DwarningAsError=true -o SymplecticPolygon.olean SymplecticPolygon.lean
lean -DwarningAsError=true -o InversionCovariance.olean InversionCovariance.lean
lean -DwarningAsError=true -o MatrixAlgebra.olean MatrixAlgebra.lean
lean -DwarningAsError=true -o ExactWitnesses.olean ExactWitnesses.lean
lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. Exact zero-float symbolic certificates + numerical replay + pytest
python python/verify_exact.py
python python/numerical_and_figures.py
pytest -v -W error tests/
```
