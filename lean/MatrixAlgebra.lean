/-
  MatrixAlgebra.lean
  Exact d x d matrix algebra over Z[i] in standalone Lean 4.36.0:
    - Geometric Hamiltonian 2*H_geo(hs) = -i sum_{s > r} [h_s, h_r]
    - Exact reversal symmetry: 2*H_geo(rev hs) = -2*H_geo(hs)
    - Exact sign-inversion symmetry: 2*H_geo(-hs) = 2*H_geo(hs)
    - Exact balance closure (Eq. (31)): appending or prepending -(sum h_j) + z*I preserves 2*H_geo
    - Exact block symplectic commutator (Theorem 5.1 factor-of-2 correction):
        -i [X, -i[Q, X]] = diag(2 B B*, -2 B* B)
        -i [X(z_s), X(z_r)] = 2 Im(conj(z_r) z_s) diag(B B*, -B* B)
    - Exact GKLS frame Dirichlet form (Theorem 10.1 core):
        (Tr(X* [C, [C, X]])).re = ||[C, X]||_2^2 >= 0, vanishing iff [C, X] = 0.
-/
import ExactComplex

namespace BlockZeno

/-- Exact `d × d` matrix over `Z[i]`. -/
abbrev Mat (d : Nat) := Fin d → Fin d → ZGauss

/-- Exact `p × q` rectangular matrix over `Z[i]`. -/
abbrev RMat (p q : Nat) := Fin p → Fin q → ZGauss

namespace Mat

def zero (d : Nat) : Mat d := fun _ _ => 0
def one (d : Nat) : Mat d := fun i j => if i = j then 1 else 0
def add {d : Nat} (A B : Mat d) : Mat d := fun i j => A i j + B i j
def sub {d : Nat} (A B : Mat d) : Mat d := fun i j => A i j - B i j
def neg {d : Nat} (A : Mat d) : Mat d := fun i j => -(A i j)
def smul {d : Nat} (c : ZGauss) (A : Mat d) : Mat d := fun i j => c * A i j
def mul {d : Nat} (A B : Mat d) : Mat d :=
  fun i j => sumZ d (fun k => A i k * B k j)
def adj {d : Nat} (A : Mat d) : Mat d := fun i j => ZGauss.conj (A j i)
def comm {d : Nat} (A B : Mat d) : Mat d := sub (mul A B) (mul B A)
def trace {d : Nat} (A : Mat d) : ZGauss := sumZ d (fun i => A i i)
def hsInner {d : Nat} (A B : Mat d) : ZGauss := trace (mul (adj A) B)
def hsNormSq {d : Nat} (A : Mat d) : Int :=
  sumInt d (fun i => sumInt d (fun j => ZGauss.normSq (A i j)))

theorem add_comm {d : Nat} (A B : Mat d) : add A B = add B A := by
  funext i j; exact ZGauss.add_comm _ _

theorem add_assoc {d : Nat} (A B C : Mat d) : add (add A B) C = add A (add B C) := by
  funext i j; exact ZGauss.add_assoc _ _ _

theorem add_zero {d : Nat} (A : Mat d) : add A (zero d) = A := by
  funext i j; exact ZGauss.add_zero _

theorem zero_add {d : Nat} (A : Mat d) : add (zero d) A = A := by
  funext i j; exact ZGauss.zero_add _

theorem neg_add {d : Nat} (A B : Mat d) : neg (add A B) = add (neg A) (neg B) := by
  funext i j; exact ZGauss.neg_add _ _

theorem neg_neg {d : Nat} (A : Mat d) : neg (neg A) = A := by
  funext i j; exact ZGauss.neg_neg _

theorem neg_zero (d : Nat) : neg (zero d) = zero d := by
  funext i j; ext <;> simp [neg, zero]

theorem add_neg_cancel {d : Nat} (A : Mat d) : add A (neg A) = zero d := by
  funext i j; exact ZGauss.add_neg_cancel _

theorem smul_add {d : Nat} (c : ZGauss) (A B : Mat d) :
    smul c (add A B) = add (smul c A) (smul c B) := by
  funext i j; exact ZGauss.left_distrib _ _ _

theorem smul_neg {d : Nat} (c : ZGauss) (A : Mat d) :
    smul c (neg A) = neg (smul c A) := by
  funext i j; exact ZGauss.mul_neg _ _

theorem smul_zero {d : Nat} (c : ZGauss) : smul c (zero d) = zero d := by
  funext i j; exact ZGauss.mul_zero _

theorem mul_add {d : Nat} (A B C : Mat d) : mul A (add B C) = add (mul A B) (mul A C) := by
  funext i j
  unfold mul add
  rw [← sumZ_add]
  apply sumZ_congr; intro k; exact ZGauss.left_distrib _ _ _

theorem add_mul {d : Nat} (A B C : Mat d) : mul (add A B) C = add (mul A C) (mul B C) := by
  funext i j
  unfold mul add
  rw [← sumZ_add]
  apply sumZ_congr; intro k; exact ZGauss.right_distrib _ _ _

theorem mul_sub {d : Nat} (A B C : Mat d) : mul A (sub B C) = sub (mul A B) (mul A C) := by
  funext i j
  unfold mul sub
  ext
  · simp only [sumZ_re, ZGauss.sub_re, ← sumInt_sub]
    apply sumInt_congr; intro k; simp; grind
  · simp only [sumZ_im, ZGauss.sub_im, ← sumInt_sub]
    apply sumInt_congr; intro k; simp; grind

theorem sub_mul {d : Nat} (A B C : Mat d) : mul (sub A B) C = sub (mul A C) (mul B C) := by
  funext i j
  unfold mul sub
  ext
  · simp only [sumZ_re, ZGauss.sub_re, ← sumInt_sub]
    apply sumInt_congr; intro k; simp; grind
  · simp only [sumZ_im, ZGauss.sub_im, ← sumInt_sub]
    apply sumInt_congr; intro k; simp; grind

theorem mul_neg {d : Nat} (A B : Mat d) : mul A (neg B) = neg (mul A B) := by
  funext i j
  unfold mul neg
  rw [← sumZ_neg]
  apply sumZ_congr; intro k; exact ZGauss.mul_neg _ _

theorem neg_mul {d : Nat} (A B : Mat d) : mul (neg A) B = neg (mul A B) := by
  funext i j
  unfold mul neg
  rw [← sumZ_neg]
  apply sumZ_congr; intro k; exact ZGauss.neg_mul _ _

theorem mul_zero {d : Nat} (A : Mat d) : mul A (zero d) = zero d := by
  funext i j
  unfold mul zero
  have h : sumZ d (fun k => A i k * 0) = sumZ d (fun _ => 0) :=
    sumZ_congr d _ _ (fun k => ZGauss.mul_zero _)
  rw [h, sumZ_zero]

theorem zero_mul {d : Nat} (A : Mat d) : mul (zero d) A = zero d := by
  funext i j
  unfold mul zero
  have h : sumZ d (fun k => 0 * A k j) = sumZ d (fun _ => 0) :=
    sumZ_congr d _ _ (fun k => ZGauss.zero_mul _)
  rw [h, sumZ_zero]

private theorem sumZ_delta_right {d : Nat} (a : Fin d) (f : Fin d → ZGauss) :
    sumZ d (fun k => f k * (if k = a then 1 else 0)) = f a := by
  have hgen : ∀ (n : Nat) (a : Fin n) (f : Fin n → ZGauss),
      sumZ n (fun k => f k * (if k = a then 1 else 0)) = f a := by
    intro n
    induction n with
    | zero => intro a; exact Fin.elim0 a
    | succ n ih =>
      intro a f
      simp only [sumZ]
      by_cases ha : a = Fin.last n
      · subst ha
        have h0 : sumZ n (fun k => f k.castSucc * (if k.castSucc = Fin.last n then 1 else 0)) = 0 := by
          have hne : ∀ k : Fin n, k.castSucc ≠ Fin.last n := by
            intro k heq; have := congrArg Fin.val heq; simp [Fin.val_last] at this; have := k.isLt; omega
          rw [sumZ_congr n _ (fun _ => 0) (fun k => by simp [hne k, ZGauss.mul_zero]), sumZ_zero]
        rw [h0, ZGauss.zero_add]; simp [ZGauss.mul_one]
      · have hlt : a.val < n := by
          have := a.isLt; have hne : a.val ≠ n := fun hv => ha (Fin.ext (by simp [Fin.val_last, hv])); omega
        let a' : Fin n := ⟨a.val, hlt⟩
        have ha' : a'.castSucc = a := Fin.ext rfl
        have hlast : Fin.last n ≠ a := fun h => ha h.symm
        simp only [hlast, ↓reduceIte, ZGauss.mul_zero, ZGauss.add_zero]
        have heq : ∀ k : Fin n, (k.castSucc = a) ↔ (k = a') := by
          intro k; rw [← ha']; constructor
          · intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castSucc] at hv; exact Fin.ext hv
          · intro h; rw [h]
        rw [sumZ_congr n _ (fun k => f k.castSucc * (if k = a' then 1 else 0)) (fun k => by simp [heq k])]
        rw [ih a' (fun k => f k.castSucc), ha']
  exact hgen d a f

private theorem sumZ_delta_left {d : Nat} (a : Fin d) (f : Fin d → ZGauss) :
    sumZ d (fun k => (if a = k then 1 else 0) * f k) = f a := by
  have h1 : sumZ d (fun k => (if a = k then 1 else 0) * f k) =
            sumZ d (fun k => f k * (if k = a then 1 else 0)) := by
    apply sumZ_congr; intro k
    by_cases h : k = a
    · subst h; simp [ZGauss.one_mul, ZGauss.mul_one]
    · have h2 : a ≠ k := fun heq => h heq.symm
      simp [h, h2, ZGauss.zero_mul, ZGauss.mul_zero]
  rw [h1, sumZ_delta_right]

theorem mul_one {d : Nat} (A : Mat d) : mul A (one d) = A := by
  funext i j; exact sumZ_delta_right j (fun k => A i k)

theorem one_mul {d : Nat} (A : Mat d) : mul (one d) A = A := by
  funext i j; exact sumZ_delta_left i (fun k => A k j)

theorem mul_smul_one {d : Nat} (A : Mat d) (z : ZGauss) :
    mul A (smul z (one d)) = smul z A := by
  funext i j
  unfold mul smul
  have h : sumZ d (fun k => A i k * (z * one d k j)) =
           z * sumZ d (fun k => A i k * one d k j) := by
    rw [← sumZ_mul_left]
    apply sumZ_congr; intro k
    rw [← ZGauss.mul_assoc, ZGauss.mul_comm (A i k) z, ZGauss.mul_assoc]
  rw [h]; unfold one; rw [sumZ_delta_right]

theorem smul_one_mul {d : Nat} (z : ZGauss) (A : Mat d) :
    mul (smul z (one d)) A = smul z A := by
  funext i j
  unfold mul smul
  have h : sumZ d (fun k => (z * one d i k) * A k j) =
           z * sumZ d (fun k => one d i k * A k j) := by
    rw [← sumZ_mul_left]
    apply sumZ_congr; intro k
    rw [ZGauss.mul_assoc]
  rw [h]; unfold one; rw [sumZ_delta_left]

theorem mul_assoc {d : Nat} (A B C : Mat d) : mul (mul A B) C = mul A (mul B C) := by
  funext i j
  unfold mul
  have h1 : sumZ d (fun k => sumZ d (fun l => A i l * B l k) * C k j) =
            sumZ d (fun k => sumZ d (fun l => (A i l * B l k) * C k j)) :=
    sumZ_congr d _ _ (fun k => (sumZ_mul_right d _ _).symm)
  have h2 : sumZ d (fun l => A i l * sumZ d (fun k => B l k * C k j)) =
            sumZ d (fun l => sumZ d (fun k => A i l * (B l k * C k j))) :=
    sumZ_congr d _ _ (fun l => (sumZ_mul_left d _ _).symm)
  rw [h1, h2, sumZ_swap]
  apply sumZ_congr; intro l; apply sumZ_congr; intro k
  exact ZGauss.mul_assoc _ _ _

theorem comm_self {d : Nat} (A : Mat d) : comm A A = zero d := by
  funext i j; unfold comm sub zero; ext <;> simp <;> omega

theorem comm_skew {d : Nat} (A B : Mat d) : comm B A = neg (comm A B) := by
  funext i j; unfold comm sub neg; ext <;> simp <;> omega

theorem comm_zero_left {d : Nat} (A : Mat d) : comm (zero d) A = zero d := by
  unfold comm; rw [zero_mul, mul_zero]; funext i j; unfold sub zero; ext <;> simp

theorem comm_zero_right {d : Nat} (A : Mat d) : comm A (zero d) = zero d := by
  unfold comm; rw [mul_zero, zero_mul]; funext i j; unfold sub zero; ext <;> simp

theorem comm_add_left {d : Nat} (A B C : Mat d) :
    comm (add A B) C = add (comm A C) (comm B C) := by
  funext i j
  unfold comm
  rw [add_mul, mul_add]
  unfold add sub
  ext <;> simp <;> omega

theorem comm_add_right {d : Nat} (A B C : Mat d) :
    comm A (add B C) = add (comm A B) (comm A C) := by
  funext i j
  unfold comm
  rw [mul_add, add_mul]
  unfold add sub
  ext <;> simp <;> omega

theorem comm_neg_left {d : Nat} (A B : Mat d) : comm (neg A) B = neg (comm A B) := by
  funext i j
  unfold comm
  rw [neg_mul, mul_neg]
  unfold sub neg
  ext <;> simp <;> omega

theorem comm_neg_right {d : Nat} (A B : Mat d) : comm A (neg B) = neg (comm A B) := by
  funext i j
  unfold comm
  rw [mul_neg, neg_mul]
  unfold sub neg
  ext <;> simp <;> omega

theorem comm_smul_one_left {d : Nat} (z : ZGauss) (A : Mat d) :
    comm (smul z (one d)) A = zero d := by
  unfold comm
  rw [smul_one_mul, mul_smul_one]
  funext i j; unfold sub zero; ext <;> simp <;> omega

theorem comm_smul_one_right {d : Nat} (A : Mat d) (z : ZGauss) :
    comm A (smul z (one d)) = zero d := by
  rw [comm_skew, comm_smul_one_left, neg_zero]

theorem trace_mul_comm {d : Nat} (A B : Mat d) : trace (mul A B) = trace (mul B A) := by
  unfold trace mul
  rw [sumZ_swap]
  apply sumZ_congr; intro k; apply sumZ_congr; intro i
  exact ZGauss.mul_comm _ _

theorem trace_add {d : Nat} (A B : Mat d) : trace (add A B) = trace A + trace B :=
  sumZ_add d _ _

theorem trace_sub {d : Nat} (A B : Mat d) : trace (sub A B) = trace A - trace B := by
  unfold trace sub
  ext
  · simp [sumZ_re, sumInt_sub]
  · simp [sumZ_im, sumInt_sub]

theorem adj_mul {d : Nat} (A B : Mat d) : adj (mul A B) = mul (adj B) (adj A) := by
  funext i j
  unfold adj mul
  ext
  · simp only [ZGauss.conj_re, sumZ_re]
    apply sumInt_congr; intro k; simp; grind
  · simp only [ZGauss.conj_im, sumZ_im, ← sumInt_neg]
    apply sumInt_congr; intro k; simp; grind

theorem adj_sub {d : Nat} (A B : Mat d) : adj (sub A B) = sub (adj A) (adj B) := by
  funext i j; unfold adj sub; ext <;> simp <;> omega

theorem adj_comm_herm {d : Nat} (C X : Mat d) (hC : adj C = C) :
    adj (comm C X) = comm (adj X) C := by
  unfold comm
  rw [adj_sub, adj_mul, adj_mul, hC]

/-- Real part of Hilbert-Schmidt norm identity: `(Tr(A† A)).re = ||A||_2^2`. -/
theorem hsInner_self_re {d : Nat} (A : Mat d) : (hsInner A A).re = hsNormSq A := by
  unfold hsInner trace mul adj hsNormSq
  rw [sumZ_re]
  have h1 : sumInt d (fun i => (sumZ d (fun k => ZGauss.conj (A k i) * A k i)).re) =
            sumInt d (fun i => sumInt d (fun k => ZGauss.normSq (A k i))) := by
    apply sumInt_congr; intro i
    rw [sumZ_re]
    apply sumInt_congr; intro k
    unfold ZGauss.normSq; simp; grind
  rw [h1, sumInt_swap]

theorem hsNormSq_nonneg {d : Nat} (A : Mat d) : 0 ≤ hsNormSq A :=
  sumInt_nonneg d _ (fun _ => sumInt_nonneg d _ (fun _ => ZGauss.normSq_nonneg _))

theorem hsNormSq_eq_zero_iff {d : Nat} (A : Mat d) : hsNormSq A = 0 ↔ A = zero d := by
  constructor
  · intro h
    have hrow := sumInt_eq_zero_of_nonneg d _ (fun _ => sumInt_nonneg d _ (fun _ => ZGauss.normSq_nonneg _)) h
    funext i j
    have hent := sumInt_eq_zero_of_nonneg d _ (fun _ => ZGauss.normSq_nonneg _) (hrow i) j
    exact (ZGauss.normSq_eq_zero_iff (A i j)).mp hent
  · intro h
    subst h
    unfold hsNormSq zero ZGauss.normSq
    simp only [ZGauss.zero_re, ZGauss.zero_im]
    have h1 : ∀ _ : Fin d, sumInt d (fun _ => (0 : Int) * 0 + 0 * 0) = 0 := fun _ => by
      simpa using sumInt_zero d
    rw [sumInt_congr d _ _ h1, sumInt_zero]

/-- Theorem 10.1 (Algebraic Core — Commutator-Frame Dirichlet Form):
    For any Hermitian matrix `C` (`C† = C`) and ANY matrix `X` in arbitrary dimension `d`,
    the single-term GKLS frame operator `-ad_C^2(X) = -[C, [C, X]]` satisfies:
      `(Tr(X† [C, [C, X]])).re = ||[C, X]||_2^2 ≥ 0`,
    and vanishes if and only if `[C, X] = 0`. -/
theorem frame_dirichlet_form {d : Nat} (C X : Mat d) (hC : adj C = C) :
    (hsInner X (comm C (comm C X))).re = hsNormSq (comm C X) := by
  rw [← hsInner_self_re]
  have htr : hsInner X (comm C (comm C X)) = hsInner (comm C X) (comm C X) := by
    unfold hsInner
    rw [adj_comm_herm C X hC]
    let Y := comm C X
    change trace (mul (adj X) (comm C Y)) = trace (mul (comm (adj X) C) Y)
    unfold comm
    rw [mul_sub, sub_mul, trace_sub, trace_sub]
    have h1 : trace (mul (adj X) (mul C Y)) = trace (mul (mul (adj X) C) Y) := by
      rw [mul_assoc]
    have h2 : trace (mul (adj X) (mul Y C)) = trace (mul (mul C (adj X)) Y) := by
      rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
    rw [h1, h2]
  rw [htr]

theorem frame_dirichlet_zero_iff {d : Nat} (C X : Mat d) (hC : adj C = C) :
    (hsInner X (comm C (comm C X))).re = 0 ↔ comm C X = zero d := by
  rw [frame_dirichlet_form C X hC, hsNormSq_eq_zero_iff]

/-! ### Ordered geometric Hamiltonian `2*H_geo(hs) = -i sum_{s > r} [h_s, h_r]` -/

/-- Sum of a list of `d × d` matrices. -/
def sumMatList {d : Nat} : List (Mat d) → Mat d
  | [] => zero d
  | A :: rest => add A (sumMatList rest)

theorem sumMatList_append {d : Nat} (L1 L2 : List (Mat d)) :
    sumMatList (L1 ++ L2) = add (sumMatList L1) (sumMatList L2) := by
  induction L1 with
  | nil => simp [sumMatList, zero_add]
  | cons A xs ih => simp [sumMatList, ih, add_assoc]

theorem sumMatList_reverse {d : Nat} (L : List (Mat d)) :
    sumMatList L.reverse = sumMatList L := by
  induction L with
  | nil => rfl
  | cons A xs ih =>
    rw [List.reverse_cons, sumMatList_append, ih]
    simp [sumMatList, add_zero, add_comm]

theorem sumMatList_map_neg {d : Nat} (L : List (Mat d)) :
    sumMatList (L.map neg) = neg (sumMatList L) := by
  induction L with
  | nil => simp [sumMatList, neg_zero]
  | cons A xs ih => simp [sumMatList, ih, neg_add]

/-- Twice the ordered geometric Hamiltonian: `twoHgeo [h_1, ..., h_m] = -i sum_{s > r} [h_s, h_r]`. -/
def twoHgeo {d : Nat} : List (Mat d) → Mat d
  | [] => zero d
  | A :: rest => add (smul (-ZGauss.I) (comm (sumMatList rest) A)) (twoHgeo rest)

theorem twoHgeo_append {d : Nat} (L1 L2 : List (Mat d)) :
    twoHgeo (L1 ++ L2) =
    add (add (twoHgeo L1) (twoHgeo L2))
        (smul (-ZGauss.I) (comm (sumMatList L2) (sumMatList L1))) := by
  induction L1 with
  | nil =>
    simp [twoHgeo, sumMatList, zero_add, comm_zero_right, smul_zero, add_zero]
  | cons A xs ih =>
    simp only [List.cons_append, twoHgeo, sumMatList, sumMatList_append, ih]
    rw [comm_add_left, comm_add_right, smul_add, smul_add]
    funext i j; unfold add; ext <;> simp <;> omega

/-- Exact reversal antisymmetry: `2*H_geo(rev hs) = -2*H_geo(hs)`. -/
theorem reversal_negates_twoHgeo {d : Nat} (L : List (Mat d)) :
    twoHgeo L.reverse = neg (twoHgeo L) := by
  induction L with
  | nil => simp [twoHgeo, neg_zero]
  | cons A xs ih =>
    rw [List.reverse_cons, twoHgeo_append, ih]
    simp only [twoHgeo, sumMatList, add_zero, comm_zero_left, smul_zero, sumMatList_reverse, comm_skew A (sumMatList xs)]
    rw [smul_neg, neg_add]
    funext i j; unfold add neg; ext <;> simp <;> omega

/-- Exact sign-inversion symmetry: negating all kicks preserves `2*H_geo` (canceling O(tau^3) in symmetrized pairs). -/
theorem sign_inversion_preserves_twoHgeo {d : Nat} (L : List (Mat d)) :
    twoHgeo (L.map neg) = twoHgeo L := by
  induction L with
  | nil => rfl
  | cons A xs ih =>
    simp only [List.map_cons, twoHgeo, sumMatList_map_neg, ih]
    rw [comm_neg_left, comm_neg_right, neg_neg]

/-- Exact balance closure by appending `h_{m+1} = -(sum h_j) + z*I` at the end (Eq. (31)). -/
theorem balance_closure_append {d : Nat} (L : List (Mat d)) (z : ZGauss) :
    twoHgeo (L ++ [add (neg (sumMatList L)) (smul z (one d))]) = twoHgeo L := by
  rw [twoHgeo_append]
  simp only [twoHgeo, sumMatList, add_zero, comm_zero_left, smul_zero]
  rw [comm_add_left, comm_neg_left, comm_self, neg_zero, comm_smul_one_left, add_zero, smul_zero, add_zero]

/-- Exact balance closure by prepending `h_0 = -(sum h_j) + z*I` at the start. -/
theorem balance_closure_prepend {d : Nat} (L : List (Mat d)) (z : ZGauss) :
    twoHgeo (add (neg (sumMatList L)) (smul z (one d)) :: L) = twoHgeo L := by
  simp only [twoHgeo]
  rw [comm_add_right, comm_neg_right, comm_self, neg_zero, comm_smul_one_right, add_zero, smul_zero, zero_add]

/-! ### Exact Block Symplectic Commutator (Theorem 5.1 Factor-of-2 Resolution) -/

/-- Block off-diagonal Hermitian matrix `X(z) = [[0, z*B], [conj(z)*B†, 0]]` on `Fin (p + q)`. -/
def blockOffDiag {p q : Nat} (B : RMat p q) (z : ZGauss) : Mat (p + q) :=
  fun i j =>
    if hi : i.val < p then
      if hj : j.val < p then 0
      else z * B ⟨i.val, hi⟩ ⟨j.val - p, by omega⟩
    else
      if hj : j.val < p then ZGauss.conj z * ZGauss.conj (B ⟨j.val, hj⟩ ⟨i.val - p, by omega⟩)
      else 0

/-- Spectral projection `Q = diag(I_p, 0_q)` on `Fin (p + q)`. -/
def blockProj (p q : Nat) : Mat (p + q) :=
  fun i j => if i = j ∧ i.val < p then 1 else 0

/-- Block diagonal target `diag(c * B B†, -c * B† B)` on `Fin (p + q)`. -/
def blockDiagTarget {p q : Nat} (B : RMat p q) (c : ZGauss) : Mat (p + q) :=
  fun i j =>
    if hi : i.val < p then
      if hj : j.val < p then
        c * sumZ q (fun k => B ⟨i.val, hi⟩ k * ZGauss.conj (B ⟨j.val, hj⟩ k))
      else 0
    else
      if hj : j.val < p then 0
      else (-c) * sumZ p (fun k => ZGauss.conj (B k ⟨i.val - p, by omega⟩) * B k ⟨j.val - p, by omega⟩)

/-- Helper splitting `sumZ (p + q)` into its first `p` and last `q` terms. -/
private theorem sumZ_add_split (p q : Nat) (f : Fin (p + q) → ZGauss) :
    sumZ (p + q) f =
      sumZ p (fun k => f ⟨k.val, by omega⟩) +
      sumZ q (fun k => f ⟨p + k.val, by omega⟩) := by
  induction q with
  | zero =>
    simp only [Nat.add_zero, sumZ, ZGauss.add_zero]
    apply sumZ_congr; intro k; rfl
  | succ q ih =>
    have hstep : sumZ (p + (q + 1)) f =
                 sumZ (p + q) (fun i => f i.castSucc) + f (Fin.last (p + q)) := rfl
    rw [hstep, ih (fun i => f i.castSucc)]
    simp only [sumZ, Fin.val_castSucc, Fin.val_last]
    rw [ZGauss.add_assoc]
    congr 1

/-- Theorem 5.1 Block Commutator Identity (for ANY `p, q : Nat`, ANY `p × q` matrix `B`, and ANY `z_s, z_r ∈ Z[i]`):
    `-i [X(z_s), X(z_r)] = 2 * Im(conj(z_r) * z_s) * diag(B B†, -B† B)`. -/
theorem blockOffDiag_comm {p q : Nat} (B : RMat p q) (zs zr : ZGauss) :
    smul (-ZGauss.I) (comm (blockOffDiag B zs) (blockOffDiag B zr)) =
    blockDiagTarget B (ZGauss.ofInt (2 * (ZGauss.conj zr * zs).im)) := by
  funext i j
  unfold smul comm sub mul blockDiagTarget
  rw [sumZ_add_split p q, sumZ_add_split p q]
  by_cases hi : i.val < p <;> by_cases hj : j.val < p
  · -- Top-left block (p × p)
    simp only [hi, hj, ↓reduceDIte]
    have hfirst1 : sumZ p (fun k => blockOffDiag B zs i ⟨k.val, by omega⟩ * blockOffDiag B zr ⟨k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr p _ (fun _ => 0) (fun k => by simp [blockOffDiag, hi, k.isLt, ZGauss.zero_mul]), sumZ_zero]
    have hfirst2 : sumZ p (fun k => blockOffDiag B zr i ⟨k.val, by omega⟩ * blockOffDiag B zs ⟨k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr p _ (fun _ => 0) (fun k => by simp [blockOffDiag, hi, k.isLt, ZGauss.zero_mul]), sumZ_zero]
    rw [hfirst1, hfirst2, ZGauss.zero_add, ZGauss.zero_add]
    have hterm1 : sumZ q (fun k => blockOffDiag B zs i ⟨p + k.val, by omega⟩ * blockOffDiag B zr ⟨p + k.val, by omega⟩ j) =
                  (zs * ZGauss.conj zr) * sumZ q (fun k => B ⟨i.val, hi⟩ k * ZGauss.conj (B ⟨j.val, hj⟩ k)) := by
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro k
      have hk : ¬(p + k.val < p) := by omega
      have hsub : p + k.val - p = k.val := by omega
      simp only [blockOffDiag, hi, hj, hk, ↓reduceDIte, hsub]
      ext <;> simp <;> grind
    have hterm2 : sumZ q (fun k => blockOffDiag B zr i ⟨p + k.val, by omega⟩ * blockOffDiag B zs ⟨p + k.val, by omega⟩ j) =
                  (zr * ZGauss.conj zs) * sumZ q (fun k => B ⟨i.val, hi⟩ k * ZGauss.conj (B ⟨j.val, hj⟩ k)) := by
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro k
      have hk : ¬(p + k.val < p) := by omega
      have hsub : p + k.val - p = k.val := by omega
      simp only [blockOffDiag, hi, hj, hk, ↓reduceDIte, hsub]
      ext <;> simp <;> grind
    rw [hterm1, hterm2]
    generalize sumZ q (fun k => B ⟨i.val, hi⟩ k * ZGauss.conj (B ⟨j.val, hj⟩ k)) = S
    ext <;> simp <;> grind
  · -- Top-right block (p × q): both terms vanish identically
    simp only [hi, hj, ↓reduceDIte]
    have h1 : sumZ p (fun k => blockOffDiag B zs i ⟨k.val, by omega⟩ * blockOffDiag B zr ⟨k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr p _ (fun _ => 0) (fun k => by simp [blockOffDiag, hi, k.isLt, ZGauss.zero_mul]), sumZ_zero]
    have h2 : sumZ q (fun k => blockOffDiag B zs i ⟨p + k.val, by omega⟩ * blockOffDiag B zr ⟨p + k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr q _ (fun _ => 0) (fun k => by
        have hk : ¬(p + k.val < p) := by omega
        simp [blockOffDiag, hk, hj, ZGauss.mul_zero]), sumZ_zero]
    have h3 : sumZ p (fun k => blockOffDiag B zr i ⟨k.val, by omega⟩ * blockOffDiag B zs ⟨k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr p _ (fun _ => 0) (fun k => by simp [blockOffDiag, hi, k.isLt, ZGauss.zero_mul]), sumZ_zero]
    have h4 : sumZ q (fun k => blockOffDiag B zr i ⟨p + k.val, by omega⟩ * blockOffDiag B zs ⟨p + k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr q _ (fun _ => 0) (fun k => by
        have hk : ¬(p + k.val < p) := by omega
        simp [blockOffDiag, hk, hj, ZGauss.mul_zero]), sumZ_zero]
    rw [h1, h2, h3, h4]; ext <;> simp
  · -- Bottom-left block (q × p): both terms vanish identically
    simp only [hi, hj, ↓reduceDIte]
    have h1 : sumZ p (fun k => blockOffDiag B zs i ⟨k.val, by omega⟩ * blockOffDiag B zr ⟨k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr p _ (fun _ => 0) (fun k => by simp [blockOffDiag, hj, k.isLt, ZGauss.mul_zero]), sumZ_zero]
    have h2 : sumZ q (fun k => blockOffDiag B zs i ⟨p + k.val, by omega⟩ * blockOffDiag B zr ⟨p + k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr q _ (fun _ => 0) (fun k => by
        have hk : ¬(p + k.val < p) := by omega
        simp [blockOffDiag, hi, hk, ZGauss.zero_mul]), sumZ_zero]
    have h3 : sumZ p (fun k => blockOffDiag B zr i ⟨k.val, by omega⟩ * blockOffDiag B zs ⟨k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr p _ (fun _ => 0) (fun k => by simp [blockOffDiag, hj, k.isLt, ZGauss.mul_zero]), sumZ_zero]
    have h4 : sumZ q (fun k => blockOffDiag B zr i ⟨p + k.val, by omega⟩ * blockOffDiag B zs ⟨p + k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr q _ (fun _ => 0) (fun k => by
        have hk : ¬(p + k.val < p) := by omega
        simp [blockOffDiag, hi, hk, ZGauss.zero_mul]), sumZ_zero]
    rw [h1, h2, h3, h4]; ext <;> simp
  · -- Bottom-right block (q × q)
    simp only [hi, hj, ↓reduceDIte]
    have hsec1 : sumZ q (fun k => blockOffDiag B zs i ⟨p + k.val, by omega⟩ * blockOffDiag B zr ⟨p + k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr q _ (fun _ => 0) (fun k => by
        have hk : ¬(p + k.val < p) := by omega
        simp [blockOffDiag, hi, hk, ZGauss.zero_mul]), sumZ_zero]
    have hsec2 : sumZ q (fun k => blockOffDiag B zr i ⟨p + k.val, by omega⟩ * blockOffDiag B zs ⟨p + k.val, by omega⟩ j) = 0 := by
      rw [sumZ_congr q _ (fun _ => 0) (fun k => by
        have hk : ¬(p + k.val < p) := by omega
        simp [blockOffDiag, hi, hk, ZGauss.zero_mul]), sumZ_zero]
    rw [hsec1, hsec2, ZGauss.add_zero, ZGauss.add_zero]
    have hterm1 : sumZ p (fun k => blockOffDiag B zs i ⟨k.val, by omega⟩ * blockOffDiag B zr ⟨k.val, by omega⟩ j) =
                  (ZGauss.conj zs * zr) * sumZ p (fun k => ZGauss.conj (B k ⟨i.val - p, by omega⟩) * B k ⟨j.val - p, by omega⟩) := by
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro k
      simp only [blockOffDiag, hi, hj, k.isLt, ↓reduceDIte]
      ext <;> simp <;> grind
    have hterm2 : sumZ p (fun k => blockOffDiag B zr i ⟨k.val, by omega⟩ * blockOffDiag B zs ⟨k.val, by omega⟩ j) =
                  (ZGauss.conj zr * zs) * sumZ p (fun k => ZGauss.conj (B k ⟨i.val - p, by omega⟩) * B k ⟨j.val - p, by omega⟩) := by
      rw [← sumZ_mul_left]
      apply sumZ_congr; intro k
      simp only [blockOffDiag, hi, hj, k.isLt, ↓reduceDIte]
      ext <;> simp <;> grind
    rw [hterm1, hterm2]
    generalize sumZ p (fun k => ZGauss.conj (B k ⟨i.val - p, by omega⟩) * B k ⟨j.val - p, by omega⟩) = S
    ext <;> simp <;> grind

/-- Exact Theorem 5.1 Corollary (Factor-of-2 Fix):
    With `X = blockOffDiag B 1` and `Y = -i [Q, X] = blockOffDiag B (-I)`,
    we have `i [X, -Y] = -i [X, Y] = diag(2 B B†, -2 B† B)` (NOT `diag(B B†, -B† B)`!). -/
theorem block_symplectic_factor_two {p q : Nat} (B : RMat p q) :
    smul (-ZGauss.I) (comm (blockOffDiag B 1) (blockOffDiag B (-ZGauss.I))) =
    blockDiagTarget B (ZGauss.ofInt 2) := by
  have h := blockOffDiag_comm B 1 (-ZGauss.I)
  have hval : (2 * (ZGauss.conj (-ZGauss.I) * 1).im) = 2 := by
    simp [ZGauss.conj]
  rw [hval] at h
  exact h

end Mat
end BlockZeno
