/-
  ExactComplex.lean
  Exact Gaussian integers Z[i] and finite-sum algebra in standalone Lean 4.36.0
  (zero Mathlib, zero Float, zero sorry, zero custom axioms).
-/

namespace BlockZeno

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      simp [Int.negSucc_eq]
      grind
    rw [h]
    exact Int.natCast_nonneg _

/-- Exact Gaussian integer `re + i * im` over `Int`. -/
structure ZGauss where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZGauss

@[ext] theorem ext {x y : ZGauss} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

def zero : ZGauss := ⟨0, 0⟩
def one : ZGauss := ⟨1, 0⟩
def I : ZGauss := ⟨0, 1⟩
def ofInt (n : Int) : ZGauss := ⟨n, 0⟩

def add (x y : ZGauss) : ZGauss := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : ZGauss) : ZGauss := ⟨x.re - y.re, x.im - y.im⟩
def neg (x : ZGauss) : ZGauss := ⟨-x.re, -x.im⟩
def mul (x y : ZGauss) : ZGauss := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : ZGauss) : ZGauss := ⟨x.re, -x.im⟩
def smul (c : Int) (x : ZGauss) : ZGauss := ⟨c * x.re, c * x.im⟩
def normSq (x : ZGauss) : Int := x.re * x.re + x.im * x.im

instance : Zero ZGauss := ⟨zero⟩
instance : One ZGauss := ⟨one⟩
instance : Add ZGauss := ⟨add⟩
instance : Sub ZGauss := ⟨sub⟩
instance : Neg ZGauss := ⟨neg⟩
instance : Mul ZGauss := ⟨mul⟩

@[simp] theorem zero_re : (0 : ZGauss).re = 0 := rfl
@[simp] theorem zero_im : (0 : ZGauss).im = 0 := rfl
@[simp] theorem one_re : (1 : ZGauss).re = 1 := rfl
@[simp] theorem one_im : (1 : ZGauss).im = 0 := rfl
@[simp] theorem I_re : I.re = 0 := rfl
@[simp] theorem I_im : I.im = 1 := rfl
@[simp] theorem ofInt_re (n : Int) : (ofInt n).re = n := rfl
@[simp] theorem ofInt_im (n : Int) : (ofInt n).im = 0 := rfl
@[simp] theorem add_re (x y : ZGauss) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : ZGauss) : (x + y).im = x.im + y.im := rfl
@[simp] theorem sub_re (x y : ZGauss) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : ZGauss) : (x - y).im = x.im - y.im := rfl
@[simp] theorem neg_re (x : ZGauss) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : ZGauss) : (-x).im = -x.im := rfl
@[simp] theorem mul_re (x y : ZGauss) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : ZGauss) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem conj_re (x : ZGauss) : (conj x).re = x.re := rfl
@[simp] theorem conj_im (x : ZGauss) : (conj x).im = -x.im := rfl
@[simp] theorem smul_re (c : Int) (x : ZGauss) : (smul c x).re = c * x.re := rfl
@[simp] theorem smul_im (c : Int) (x : ZGauss) : (smul c x).im = c * x.im := rfl

theorem add_comm (x y : ZGauss) : x + y = y + x := by ext <;> simp <;> omega
theorem add_assoc (x y z : ZGauss) : (x + y) + z = x + (y + z) := by ext <;> simp <;> omega
theorem add_zero (x : ZGauss) : x + 0 = x := by ext <;> simp
theorem zero_add (x : ZGauss) : 0 + x = x := by ext <;> simp
theorem add_neg_cancel (x : ZGauss) : x + (-x) = 0 := by ext <;> simp <;> omega
theorem sub_eq_add_neg (x y : ZGauss) : x - y = x + (-y) := by ext <;> simp <;> omega
theorem neg_add (x y : ZGauss) : -(x + y) = -x + -y := by ext <;> simp <;> omega
theorem neg_neg (x : ZGauss) : -(-x) = x := by ext <;> simp

theorem mul_comm (x y : ZGauss) : x * y = y * x := by
  ext <;> simp [Int.mul_comm, Int.add_comm]

theorem mul_assoc (x y z : ZGauss) : (x * y) * z = x * (y * z) := by
  ext <;> simp <;> grind

theorem mul_one (x : ZGauss) : x * 1 = x := by ext <;> simp
theorem one_mul (x : ZGauss) : 1 * x = x := by ext <;> simp
theorem mul_zero (x : ZGauss) : x * 0 = 0 := by ext <;> simp
theorem zero_mul (x : ZGauss) : 0 * x = 0 := by ext <;> simp
theorem left_distrib (x y z : ZGauss) : x * (y + z) = x * y + x * z := by ext <;> simp <;> grind
theorem right_distrib (x y z : ZGauss) : (x + y) * z = x * z + y * z := by ext <;> simp <;> grind
theorem mul_neg (x y : ZGauss) : x * (-y) = -(x * y) := by ext <;> simp <;> grind
theorem neg_mul (x y : ZGauss) : (-x) * y = -(x * y) := by ext <;> simp <;> grind
theorem conj_conj (x : ZGauss) : conj (conj x) = x := by ext <;> simp
theorem conj_add (x y : ZGauss) : conj (x + y) = conj x + conj y := by ext <;> simp <;> omega
theorem conj_neg (x : ZGauss) : conj (-x) = -(conj x) := by ext <;> simp
theorem conj_mul (x y : ZGauss) : conj (x * y) = conj x * conj y := by ext <;> simp <;> grind
theorem I_mul_I : I * I = ofInt (-1) := by ext <;> simp

theorem normSq_nonneg (x : ZGauss) : 0 ≤ normSq x := by
  unfold normSq
  have h1 : 0 ≤ x.re * x.re := int_sq_nonneg x.re
  have h2 : 0 ≤ x.im * x.im := int_sq_nonneg x.im
  omega

theorem normSq_eq_zero_iff (x : ZGauss) : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold normSq at h
    have h1 : 0 ≤ x.re * x.re := int_sq_nonneg x.re
    have h2 : 0 ≤ x.im * x.im := int_sq_nonneg x.im
    have hre0 : x.re * x.re = 0 := by omega
    have him0 : x.im * x.im = 0 := by omega
    have hre : x.re = 0 := by
      cases Int.mul_eq_zero.mp hre0 <;> assumption
    have him : x.im = 0 := by
      cases Int.mul_eq_zero.mp him0 <;> assumption
    ext <;> simp [hre, him]
  · intro h
    subst h
    rfl

theorem conj_mul_self_re (x : ZGauss) : (conj x * x).re = normSq x := by
  unfold normSq; simp <;> grind

theorem conj_mul_self_im (x : ZGauss) : (conj x * x).im = 0 := by
  simp <;> grind

end ZGauss

/-- Recursive finite sum over `Fin n` (additive, `Int`). -/
def sumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n (fun i => f i.castSucc) + f (Fin.last n)

/-- Recursive finite sum over `Fin n` (`ZGauss`). -/
def sumZ : (n : Nat) → (Fin n → ZGauss) → ZGauss
  | 0, _ => 0
  | n + 1, f => sumZ n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumInt, ih]

theorem sumInt_add (n : Nat) (f g : Fin n → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_sub (n : Nat) (f g : Fin n → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_neg (n : Nat) (f : Fin n → Int) :
    sumInt n (fun i => -f i) = -(sumInt n f) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    grind

theorem sumInt_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    grind

theorem sumInt_nonneg (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last n)
    omega

theorem sumInt_eq_zero_of_nonneg (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i)
    (hsum : sumInt n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumInt] at hsum
    have h1 : 0 ≤ sumInt n (fun i => f i.castSucc) :=
      sumInt_nonneg n (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 : 0 ≤ f (Fin.last n) := hf (Fin.last n)
    have hs0 : sumInt n (fun i => f i.castSucc) = 0 := by omega
    have hl0 : f (Fin.last n) = 0 := by omega
    intro i
    refine Fin.lastCases hl0 (fun j => ih (fun k => f k.castSucc) (fun k => hf k.castSucc) hs0 j) i

theorem sumInt_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, h (Fin.last n)]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)]

theorem sumInt_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp [sumInt, sumInt_zero]
  | succ m ih =>
    simp only [sumInt, ih, sumInt_add]

theorem sumZ_re (n : Nat) (f : Fin n → ZGauss) :
    (sumZ n f).re = sumInt n (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumZ, sumInt, ih]

theorem sumZ_im (n : Nat) (f : Fin n → ZGauss) :
    (sumZ n f).im = sumInt n (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumZ, sumInt, ih]

theorem sumZ_congr (n : Nat) (f g : Fin n → ZGauss) (h : ∀ i, f i = g i) :
    sumZ n f = sumZ n g := by
  ext
  · rw [sumZ_re, sumZ_re]; exact sumInt_congr n _ _ (fun i => by rw [h i])
  · rw [sumZ_im, sumZ_im]; exact sumInt_congr n _ _ (fun i => by rw [h i])

theorem sumZ_zero (n : Nat) : sumZ n (fun _ => 0) = 0 := by
  ext <;> simp [sumZ_re, sumZ_im, sumInt_zero]

theorem sumZ_add (n : Nat) (f g : Fin n → ZGauss) :
    sumZ n (fun i => f i + g i) = sumZ n f + sumZ n g := by
  ext
  · simp [sumZ_re, sumInt_add]
  · simp [sumZ_im, sumInt_add]

theorem sumZ_neg (n : Nat) (f : Fin n → ZGauss) :
    sumZ n (fun i => -f i) = -(sumZ n f) := by
  ext
  · simp [sumZ_re, sumInt_neg]
  · simp [sumZ_im, sumInt_neg]

theorem sumZ_mul_left (n : Nat) (c : ZGauss) (f : Fin n → ZGauss) :
    sumZ n (fun i => c * f i) = c * sumZ n f := by
  induction n with
  | zero => simp [sumZ, ZGauss.mul_zero]
  | succ n ih => simp only [sumZ, ih, ZGauss.left_distrib]

theorem sumZ_mul_right (n : Nat) (f : Fin n → ZGauss) (c : ZGauss) :
    sumZ n (fun i => f i * c) = sumZ n f * c := by
  induction n with
  | zero => simp [sumZ, ZGauss.zero_mul]
  | succ n ih => simp only [sumZ, ih, ZGauss.right_distrib]

theorem sumZ_swap (m n : Nat) (f : Fin m → Fin n → ZGauss) :
    sumZ m (fun i => sumZ n (fun j => f i j)) =
    sumZ n (fun j => sumZ m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumZ, sumZ_zero]
  | succ m ih => simp only [sumZ, ih, sumZ_add]

end BlockZeno