/-
  ExactWitnesses.lean
  Machine-checked exact certificates in standalone Lean 4.36.0 (zero Mathlib, zero native_decide):
    1. Tetrahedral Pauli architecture (Section 11, Eqs. (32)-(34)):
       - Exact balance, zero mean over all 24 permutations in S_4
       - Exact variance sum = 3072 => E||H_sigma||_2^2 = 32
       - Exact GKLS generator: Q(I)=0, Q(X)=-64/3 X, Q(Y)=-64/3 Y, Q(Z)=-64/3 Z
       - Exact primitive fixed algebra: Q(M) = 0 <-> M is scalar (C * I)
    2. Qutrit (d=3, m=4) and Rank-Four (d=4, m=4) Theorem 5.1 exact equality certificates
    3. Multi-block ancilla-free witness saturation & strict gap osc_A(F) = 3 < 4 = global osc(F)
    4. Middle-insertion counterexample for balance closure (Eq. (31)).
-/
import ExactComplex
import SymplecticPolygon
import InversionCovariance
import MatrixAlgebra

namespace BlockZeno

open Mat

/-! ### 1. Exact Pauli matrices and Tetrahedral Architecture (Section 11) -/

def pauliI : Mat 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | _, _ => 0

def pauliX : Mat 2 := fun i j =>
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 0 => 1
  | _, _ => 0

def pauliY : Mat 2 := fun i j =>
  match i.val, j.val with
  | 0, 1 => -ZGauss.I
  | 1, 0 => ZGauss.I
  | _, _ => 0

def pauliZ : Mat 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => -1
  | _, _ => 0

def tetraKicks (k : Fin 4) : Mat 2 :=
  match k.val with
  | 0 => Mat.add (Mat.add pauliX pauliY) pauliZ
  | 1 => Mat.sub (Mat.sub pauliX pauliY) pauliZ
  | 2 => Mat.sub (Mat.add (Mat.neg pauliX) pauliY) pauliZ
  | _ => Mat.add (Mat.sub (Mat.neg pauliX) pauliY) pauliZ

def tetraKickList : List (Mat 2) :=
  [tetraKicks 0, tetraKicks 1, tetraKicks 2, tetraKicks 3]

/-- Helper for 2x2 matrix extensionality via explicit entries. -/
private theorem mat2_ext {A B : Mat 2}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact h11

/-- Tetrahedral kicks are exactly balanced: h_1 + h_2 + h_3 + h_4 = 0. -/
theorem tetra_balanced : sumMatList tetraKickList = Mat.zero 2 := by
  apply mat2_ext <;> decide

/-- Twice the geometric Hamiltonian for ordering `σ ∈ S_4` of the tetrahedral loop. -/
def tetraTwoH (σ : Perm 4) : Mat 2 :=
  twoHgeo [tetraKicks (σ.toFun 0), tetraKicks (σ.toFun 1),
           tetraKicks (σ.toFun 2), tetraKicks (σ.toFun 3)]

/-- Exact pair commutator `C_jk = i [h_j, h_k]`. -/
def tetraC (j k : Fin 4) : Mat 2 :=
  Mat.smul ZGauss.I (Mat.comm (tetraKicks j) (tetraKicks k))

/-- Exact 24-scaled GKLS generator `24 * Q(M) = - sum_{j < k} [C_jk, [C_jk, M]]`. -/
def tetraQ24 (M : Mat 2) : Mat 2 :=
  Mat.neg (
    Mat.add (Mat.comm (tetraC 0 1) (Mat.comm (tetraC 0 1) M))
    (Mat.add (Mat.comm (tetraC 0 2) (Mat.comm (tetraC 0 2) M))
    (Mat.add (Mat.comm (tetraC 0 3) (Mat.comm (tetraC 0 3) M))
    (Mat.add (Mat.comm (tetraC 1 2) (Mat.comm (tetraC 1 2) M))
    (Mat.add (Mat.comm (tetraC 1 3) (Mat.comm (tetraC 1 3) M))
             (Mat.comm (tetraC 2 3) (Mat.comm (tetraC 2 3) M)))))))

/-- Exact zero mean over all 24 permutations of S_4: `sum_{σ ∈ S_4} (2 H_σ) = 0`. -/
theorem tetra_mean_zero_entry (i j : Fin 2) :
    sumList (Perm.allPerms 4) (fun σ => (tetraTwoH σ i j).re) = 0 ∧
    sumList (Perm.allPerms 4) (fun σ => (tetraTwoH σ i j).im) = 0 := by
  revert i j
  decide

/-- Exact second moment over all 24 permutations of S_4:
    `sum_{σ ∈ S_4} ||2 H_σ||_2^2 = 3072 = 24 * 4 * 32`, certifying `E ||H_σ||_2^2 = 32` (Eq. (33)). -/
theorem tetra_variance_exact :
    sumList (Perm.allPerms 4) (fun σ => Mat.hsNormSq (tetraTwoH σ)) = 3072 := by
  decide

/-- Exact isotropic depolarization spectrum (Eq. (34)):
    `24 Q(I) = 0`, `24 Q(P) = -512 P` (`=> Q(P) = -(64/3) P`) for `P ∈ {X, Y, Z}`. -/
theorem tetra_Q24_I : tetraQ24 pauliI = Mat.zero 2 := by
  apply mat2_ext <;> decide

theorem tetra_Q24_X : tetraQ24 pauliX = Mat.smul (ZGauss.ofInt (-512)) pauliX := by
  apply mat2_ext <;> decide

theorem tetra_Q24_Y : tetraQ24 pauliY = Mat.smul (ZGauss.ofInt (-512)) pauliY := by
  apply mat2_ext <;> decide

theorem tetra_Q24_Z : tetraQ24 pauliZ = Mat.smul (ZGauss.ofInt (-512)) pauliZ := by
  apply mat2_ext <;> decide

/-- Exact primitive fixed algebra theorem for the tetrahedral GKLS generator:
    For EVERY 2x2 matrix `M` over `Z[i]`, `24 * Q(M) = 0 ↔ M` is scalar (`M 0 0 = M 1 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0`). -/
theorem tetra_fixed_algebra (M : Mat 2) :
    tetraQ24 M = Mat.zero 2 ↔ (M 0 0 = M 1 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0) := by
  have h00 : (tetraQ24 M 0 0).re = 256 * ((M 1 1).re - (M 0 0).re) ∧
             (tetraQ24 M 0 0).im = 256 * ((M 1 1).im - (M 0 0).im) := by
    simp [tetraQ24, tetraC, tetraKicks, pauliX, pauliY, pauliZ,
          Mat.neg, Mat.add, Mat.sub, Mat.comm, Mat.mul, Mat.smul,
          sumZ] <;> grind
  have h01 : (tetraQ24 M 0 1).re = -512 * (M 0 1).re ∧
             (tetraQ24 M 0 1).im = -512 * (M 0 1).im := by
    simp [tetraQ24, tetraC, tetraKicks, pauliX, pauliY, pauliZ,
          Mat.neg, Mat.add, Mat.sub, Mat.comm, Mat.mul, Mat.smul,
          sumZ] <;> grind
  have h10 : (tetraQ24 M 1 0).re = -512 * (M 1 0).re ∧
             (tetraQ24 M 1 0).im = -512 * (M 1 0).im := by
    simp [tetraQ24, tetraC, tetraKicks, pauliX, pauliY, pauliZ,
          Mat.neg, Mat.add, Mat.sub, Mat.comm, Mat.mul, Mat.smul,
          sumZ] <;> grind
  have h11 : (tetraQ24 M 1 1).re = 256 * ((M 0 0).re - (M 1 1).re) ∧
             (tetraQ24 M 1 1).im = 256 * ((M 0 0).im - (M 1 1).im) := by
    simp [tetraQ24, tetraC, tetraKicks, pauliX, pauliY, pauliZ,
          Mat.neg, Mat.add, Mat.sub, Mat.comm, Mat.mul, Mat.smul,
          sumZ] <;> grind
  constructor
  · intro h
    have e00 := congrArg (fun A => A 0 0) h
    have e01 := congrArg (fun A => A 0 1) h
    have e10 := congrArg (fun A => A 1 0) h
    have r00 := congrArg ZGauss.re e00; have i00 := congrArg ZGauss.im e00
    have r01 := congrArg ZGauss.re e01; have i01 := congrArg ZGauss.im e01
    have r10 := congrArg ZGauss.re e10; have i10 := congrArg ZGauss.im e10
    simp only [Mat.zero, ZGauss.zero_re, ZGauss.zero_im] at r00 i00 r01 i01 r10 i10
    refine ⟨?_, ?_, ?_⟩
    · ext <;> omega
    · ext <;> simp <;> omega
    · ext <;> simp <;> omega
  · rintro ⟨hd, h1, h2⟩
    apply mat2_ext
    · ext
      · rw [h00.1, hd]; simp [Mat.zero]
      · rw [h00.2, hd]; simp [Mat.zero]
    · ext
      · rw [h01.1, h1]; simp [Mat.zero]
      · rw [h01.2, h1]; simp [Mat.zero]
    · ext
      · rw [h10.1, h2]; simp [Mat.zero]
      · rw [h10.2, h2]; simp [Mat.zero]
    · ext
      · rw [h11.1, hd]; simp [Mat.zero]
      · rw [h11.2, hd]; simp [Mat.zero]

/-! ### 2. Qutrit (d=3, m=4) and Rank-Four (d=4, m=4) Theorem 5.1 Equality Certificates -/

/-- Exact 1x2 coupling `B = [1, 0]` inside `Fin (1 + 2) = Fin 3`. -/
def qutritB : RMat 1 2 := fun _ j => if j.val = 0 then 1 else 0

def qutritKicks : List (Mat 3) :=
  [blockOffDiag qutritB 1, blockOffDiag qutritB ZGauss.I,
   blockOffDiag qutritB (-1), blockOffDiag qutritB (-ZGauss.I)]

/-- Helper for 3x3 matrix extensionality. -/
private theorem mat3_ext {A B : Mat 3} (h : ∀ i j : Fin 3, A i j = B i j) : A = B := by
  funext i j; exact h i j

/-- Qutrit loop is balanced (`sum h_j = 0`). -/
theorem qutrit_balanced : sumMatList qutritKicks = Mat.zero 3 := by
  apply mat3_ext; decide

/-- Qutrit loop generates exact target `2*F = diag(4, -4, 0)` (so `F = diag(2, -2, 0)`, `||F||_1 = 4`). -/
def qutritTarget2 : Mat 3 := fun i j =>
  if i = j then
    match i.val with
    | 0 => ZGauss.ofInt 4
    | 1 => ZGauss.ofInt (-4)
    | _ => 0
  else 0

theorem qutrit_Hgeo_exact : twoHgeo qutritKicks = qutritTarget2 := by
  apply mat3_ext; decide

/-- Qutrit loop saturates Theorem 5.1 with equality: each `||h_j||_2^2 = 2`, so `S_2^2 = (4*sqrt(2))^2 = 32 = 2*4*tan(pi/4)*||F||_1`. -/
theorem qutrit_saturates_thm51 :
    hsNormSq (blockOffDiag qutritB 1) = 2 ∧
    hsNormSq (blockOffDiag qutritB ZGauss.I) = 2 ∧
    hsNormSq (blockOffDiag qutritB (-1)) = 2 ∧
    hsNormSq (blockOffDiag qutritB (-ZGauss.I)) = 2 ∧
    16 * hsNormSq (blockOffDiag qutritB 1) = 2 * 4 * 4 := by
  decide

/-- Exact 2x2 coupling `B = diag(2, 1)` inside `Fin (2 + 2) = Fin 4` (giving sign-paired spectrum `(8, 2, -8, -2)`). -/
def rank4B : RMat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ZGauss.ofInt 2
  | 1, 1 => 1
  | _, _ => 0

def rank4Kicks : List (Mat 4) :=
  [blockOffDiag rank4B 1, blockOffDiag rank4B ZGauss.I,
   blockOffDiag rank4B (-1), blockOffDiag rank4B (-ZGauss.I)]

private theorem mat4_ext {A B : Mat 4} (h : ∀ i j : Fin 4, A i j = B i j) : A = B := by
  funext i j; exact h i j

theorem rank4_balanced : sumMatList rank4Kicks = Mat.zero 4 := by
  apply mat4_ext; decide

def rank4Target2 : Mat 4 := fun i j =>
  if i = j then
    match i.val with
    | 0 => ZGauss.ofInt 16
    | 1 => ZGauss.ofInt 4
    | 2 => ZGauss.ofInt (-16)
    | _ => ZGauss.ofInt (-4)
  else 0

theorem rank4_Hgeo_exact : twoHgeo rank4Kicks = rank4Target2 := by
  apply mat4_ext; decide

/-- Rank-four loop saturates Theorem 5.1 with equality:
    each `||h_j||_2^2 = 10`, so `S_2^2 = (4*sqrt(10))^2 = 160 = 2*4*tan(pi/4)*||F||_1` (`||F||_1 = 20`). -/
theorem rank4_saturates_thm51 :
    hsNormSq (blockOffDiag rank4B 1) = 10 ∧
    hsNormSq (blockOffDiag rank4B ZGauss.I) = 10 ∧
    hsNormSq (blockOffDiag rank4B (-1)) = 10 ∧
    hsNormSq (blockOffDiag rank4B (-ZGauss.I)) = 10 ∧
    16 * hsNormSq (blockOffDiag rank4B 1) = 2 * 4 * 20 := by
  decide

/-! ### 3. Multi-Block Ancilla-Free Witness Separation & Middle-Insertion Counterexample -/

/-- Two-block diagonal Hermitian `F = diag(2, -1, -1) ⊕ diag(1, 1, -2)` on `C^3 ⊕ C^3`:
    block oscillations are both `3`, whereas global `lambda_max(F) - lambda_min(F) = 4`. -/
def multiBlockF : Mat 6 := fun i j =>
  if i = j then
    match i.val with
    | 0 => ZGauss.ofInt 2
    | 1 => ZGauss.ofInt (-1)
    | 2 => ZGauss.ofInt (-1)
    | 3 => ZGauss.ofInt 1
    | 4 => ZGauss.ofInt 1
    | _ => ZGauss.ofInt (-2)
  else 0

/-- Scaled ancilla-free witness state `2 |psi><psi|` for `|psi> = (|e_0> + |e_1>)/sqrt(2)` in Block 1. -/
def multiBlockWitness2 : Mat 6 := fun i j =>
  if (i.val = 0 ∨ i.val = 1) ∧ (j.val = 0 ∨ j.val = 1) then 1 else 0

/-- The commutator `K = -i [F, 2 |psi><psi|]` satisfies `K^2 = diag(9, 9, 0, 0, 0, 0)`,
    so `K` has singular values `(3, 3, 0, 0, 0, 0)` and `||-i[F, |psi><psi|]||_1 = (3+3)/2 = 3 = osc_A(F) < 4`. -/
def multiBlockComm2 : Mat 6 := Mat.smul (-ZGauss.I) (Mat.comm multiBlockF multiBlockWitness2)

def multiBlockCommSqExpected : Mat 6 := fun i j =>
  if i = j ∧ (i.val = 0 ∨ i.val = 1) then ZGauss.ofInt 9 else 0

theorem multiblock_witness_exact :
    Mat.mul multiBlockComm2 multiBlockComm2 = multiBlockCommSqExpected := by
  funext i j; revert i j; decide

/-- Counterexample showing balance closure Eq. (31) holds for append/prepend, NOT middle insertion:
    inserting `h_3 = -(X + Y)` between `X` and `Y` changes `2*H_geo` (actually flips its sign from `-2Z` to `+2Z`). -/
theorem balance_closure_middle_changes_Hgeo :
    twoHgeo [pauliX, Mat.neg (Mat.add pauliX pauliY), pauliY] ≠ twoHgeo [pauliX, pauliY] := by
  intro h
  have h00 := congrArg (fun A => A 0 0) h
  revert h00
  decide

end BlockZeno
