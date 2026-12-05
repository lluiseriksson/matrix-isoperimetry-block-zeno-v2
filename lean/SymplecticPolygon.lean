/-
  SymplecticPolygon.lean
  Arbitrary-dimension Cauchy-Schwarz, exact m=3 symplectic polygon isoperimetric
  inequality (Lemma 3.1 for m=3, arbitrary d), and closed-loop symplectic area
  reductions for m=3 and m=4 in standalone Lean 4.36.0.
-/
import ExactComplex

namespace BlockZeno

/-- Helper: if `0 ≤ y` and `x * x ≤ y * y`, then `x ≤ y`. -/
theorem int_le_of_sq_le_sq {x y : Int} (hy : 0 ≤ y) (hsq : x * x ≤ y * y) : x ≤ y := by
  if h : x ≤ y then exact h
  else
    have hgt : y < x := by omega
    have hpos : 0 < (x - y) * (x + y) := Int.mul_pos (by omega) (by omega)
    have hdiff : (x - y) * (x + y) = x * x - y * y := by grind
    omega

/-- Hermitian inner product `<x, y> = sum_q conj(x_q) * y_q` in `Z[i]^d`. -/
def inner (d : Nat) (x y : Fin d → ZGauss) : ZGauss :=
  sumZ d (fun q => ZGauss.conj (x q) * y q)

/-- Squared Euclidean norm `||x||^2 = sum_q |x_q|^2` in `Z[i]^d`. -/
def normSqVec (d : Nat) (x : Fin d → ZGauss) : Int :=
  sumInt d (fun q => ZGauss.normSq (x q))

/-- Vector addition in `Z[i]^d`. -/
def vadd {d : Nat} (x y : Fin d → ZGauss) : Fin d → ZGauss :=
  fun q => x q + y q

/-- Vector negation in `Z[i]^d`. -/
def vneg {d : Nat} (x : Fin d → ZGauss) : Fin d → ZGauss :=
  fun q => -(x q)

theorem normSqVec_nonneg (d : Nat) (x : Fin d → ZGauss) : 0 ≤ normSqVec d x :=
  sumInt_nonneg d _ (fun q => ZGauss.normSq_nonneg (x q))

theorem inner_re (d : Nat) (x y : Fin d → ZGauss) :
    (inner d x y).re = sumInt d (fun q => (x q).re * (y q).re + (x q).im * (y q).im) := by
  unfold inner
  rw [sumZ_re]
  apply sumInt_congr
  intro q
  simp
  grind

theorem inner_im (d : Nat) (x y : Fin d → ZGauss) :
    (inner d x y).im = sumInt d (fun q => (x q).re * (y q).im - (x q).im * (y q).re) := by
  unfold inner
  rw [sumZ_im]
  apply sumInt_congr
  intro q
  simp
  grind

theorem inner_im_self (d : Nat) (x : Fin d → ZGauss) : (inner d x x).im = 0 := by
  rw [inner_im]
  have h0 : sumInt d (fun q => (x q).re * (x q).im - (x q).im * (x q).re) =
            sumInt d (fun _ => 0) :=
    sumInt_congr d _ _ (fun q => by grind)
  rw [h0, sumInt_zero]

theorem inner_im_skew (d : Nat) (x y : Fin d → ZGauss) :
    (inner d x y).im = -((inner d y x).im) := by
  rw [inner_im, inner_im, ← sumInt_neg]
  apply sumInt_congr
  intro q
  grind

theorem inner_im_add_left (d : Nat) (x y z : Fin d → ZGauss) :
    (inner d (vadd x y) z).im = (inner d x z).im + (inner d y z).im := by
  rw [inner_im, inner_im, inner_im, ← sumInt_add]
  apply sumInt_congr
  intro q
  unfold vadd
  simp
  grind

theorem inner_im_add_right (d : Nat) (x y z : Fin d → ZGauss) :
    (inner d x (vadd y z)).im = (inner d x y).im + (inner d x z).im := by
  rw [inner_im, inner_im, inner_im, ← sumInt_add]
  apply sumInt_congr
  intro q
  unfold vadd
  simp
  grind

theorem inner_im_neg_left (d : Nat) (x y : Fin d → ZGauss) :
    (inner d (vneg x) y).im = -((inner d x y).im) := by
  rw [inner_im, inner_im, ← sumInt_neg]
  apply sumInt_congr
  intro q
  unfold vneg
  simp
  grind

/-- Exact law of cosines in `Z[i]^d`: `||x + y||^2 = ||x||^2 + ||y||^2 + 2 Re<y, x>`. -/
theorem normSq_vadd (d : Nat) (x y : Fin d → ZGauss) :
    normSqVec d (vadd x y) = normSqVec d x + normSqVec d y + 2 * (inner d y x).re := by
  unfold normSqVec vadd
  rw [inner_re, ← sumInt_mul_left, ← sumInt_add, ← sumInt_add]
  apply sumInt_congr
  intro q
  unfold ZGauss.normSq
  simp
  grind

/-- Pointwise Lagrange identity for two complex pairs:
    `|a*d - b*c|^2 = |a|^2*|d|^2 + |b|^2*|c|^2 - 2*(Re(conj(a)*c)*Re(conj(b)*d) + Im(conj(a)*c)*Im(conj(b)*d))`. -/
private theorem lagrange_pointwise (a b c d : ZGauss) :
    ZGauss.normSq (a * d - b * c) =
      ZGauss.normSq a * ZGauss.normSq d + ZGauss.normSq b * ZGauss.normSq c
      - 2 * ((a.re * c.re + a.im * c.im) * (b.re * d.re + b.im * d.im)
           + (a.re * c.im - a.im * c.re) * (b.re * d.im - b.im * d.re)) := by
  unfold ZGauss.normSq
  simp
  grind

/-- Arbitrary-dimension complex Cauchy-Schwarz inequality in `Z[i]^d`:
    `(Re<x, y>)^2 + (Im<x, y>)^2 ≤ ||x||^2 * ||y||^2`. -/
theorem cauchy_schwarz_complex (d : Nat) (x y : Fin d → ZGauss) :
    (inner d x y).re * (inner d x y).re + (inner d x y).im * (inner d x y).im
      ≤ normSqVec d x * normSqVec d y := by
  induction d with
  | zero =>
    simp [inner, normSqVec, sumZ, sumInt]
  | succ d ih =>
    let x' : Fin d → ZGauss := fun i => x i.castSucc
    let y' : Fin d → ZGauss := fun i => y i.castSucc
    let xl : ZGauss := x (Fin.last d)
    let yl : ZGauss := y (Fin.last d)
    have hih := ih x' y'
    have hre : (inner (d + 1) x y).re = (inner d x' y').re + (xl.re * yl.re + xl.im * yl.im) := by
      rw [inner_re, inner_re]; simp [sumInt, x', y', xl, yl]
    have him : (inner (d + 1) x y).im = (inner d x' y').im + (xl.re * yl.im - xl.im * yl.re) := by
      rw [inner_im, inner_im]; simp [sumInt, x', y', xl, yl]
    have hnx : normSqVec (d + 1) x = normSqVec d x' + ZGauss.normSq xl := by
      unfold normSqVec; simp [sumInt, x', xl]
    have hny : normSqVec (d + 1) y = normSqVec d y' + ZGauss.normSq yl := by
      unfold normSqVec; simp [sumInt, y', yl]
    let res : Int := sumInt d (fun q => ZGauss.normSq (x' q * yl - xl * y' q))
    have hres_nn : 0 ≤ res := sumInt_nonneg d _ (fun q => ZGauss.normSq_nonneg _)
    have hres_expand : res =
        normSqVec d x' * ZGauss.normSq yl + ZGauss.normSq xl * normSqVec d y'
        - 2 * ((inner d x' y').re * (xl.re * yl.re + xl.im * yl.im)
             + (inner d x' y').im * (xl.re * yl.im - xl.im * yl.re)) := by
      unfold res normSqVec
      rw [inner_re, inner_im]
      rw [← sumInt_mul_right, ← sumInt_mul_left, ← sumInt_mul_right, ← sumInt_mul_right]
      rw [← sumInt_add, ← sumInt_add, ← sumInt_mul_left, ← sumInt_sub]
      apply sumInt_congr
      intro q
      exact lagrange_pointwise (x' q) xl (y' q) yl
    rw [hre, him, hnx, hny]
    have hxl : ZGauss.normSq xl = xl.re * xl.re + xl.im * xl.im := rfl
    have hyl : ZGauss.normSq yl = yl.re * yl.re + yl.im * yl.im := rfl
    have hdiff :
        (normSqVec d x' + ZGauss.normSq xl) * (normSqVec d y' + ZGauss.normSq yl) -
        (((inner d x' y').re + (xl.re * yl.re + xl.im * yl.im)) *
          ((inner d x' y').re + (xl.re * yl.re + xl.im * yl.im)) +
         ((inner d x' y').im + (xl.re * yl.im - xl.im * yl.re)) *
          ((inner d x' y').im + (xl.re * yl.im - xl.im * yl.re)))
        = (normSqVec d x' * normSqVec d y' -
            ((inner d x' y').re * (inner d x' y').re + (inner d x' y').im * (inner d x' y').im))
          + res := by
      rw [hres_expand, hxl, hyl]
      grind
    omega

/-- Exact 3-variable AM-GM SOS identity:
    `2 * ((u + v + w)^3 - 27*u*v*w) = (u+v+w)*((u-v)^2+(v-w)^2+(w-u)^2) + 6*(u*(v-w)^2+v*(w-u)^2+w*(u-v)^2)`. -/
theorem amgm3_cube (u v w : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27 * u * v * w ≤ (u + v + w) * (u + v + w) * (u + v + w) := by
  have h1 : 0 ≤ (u - v) * (u - v) := int_sq_nonneg (u - v)
  have h2 : 0 ≤ (v - w) * (v - w) := int_sq_nonneg (v - w)
  have h3 : 0 ≤ (w - u) * (w - u) := int_sq_nonneg (w - u)
  have hs1 : 0 ≤ (u + v + w) * ((u - v) * (u - v) + (v - w) * (v - w) + (w - u) * (w - u)) :=
    Int.mul_nonneg (by omega) (by omega)
  have hs2 : 0 ≤ u * ((v - w) * (v - w)) := Int.mul_nonneg hu h2
  have hs3 : 0 ≤ v * ((w - u) * (w - u)) := Int.mul_nonneg hv h3
  have hs4 : 0 ≤ w * ((u - v) * (u - v)) := Int.mul_nonneg hw h1
  have hid :
      2 * ((u + v + w) * (u + v + w) * (u + v + w) - 27 * u * v * w) =
      (u + v + w) * ((u - v) * (u - v) + (v - w) * (v - w) + (w - u) * (w - u)) +
      6 * (u * ((v - w) * (v - w)) + v * ((w - u) * (w - u)) + w * ((u - v) * (u - v))) := by
    grind
  omega

/-- Closed 3-edge symplectic area identity: if `x₁ + x₂ + x₃ = 0`, then
    `Im<x₂, x₁> + Im<x₃, x₁> + Im<x₃, x₂> = Im<x₂, x₁>`. -/
theorem closed_triangle_symplectic_sum (d : Nat) (x1 x2 x3 : Fin d → ZGauss)
    (hclosed : ∀ q, x1 q + x2 q + x3 q = 0) :
    (inner d x2 x1).im + (inner d x3 x1).im + (inner d x3 x2).im = (inner d x2 x1).im := by
  have hx3 : x3 = vneg (vadd x1 x2) := by
    funext q
    have hq := hclosed q
    unfold vneg vadd
    ext
    · have hre := congrArg ZGauss.re hq; simp at hre ⊢; omega
    · have him := congrArg ZGauss.im hq; simp at him ⊢; omega
  rw [hx3, inner_im_neg_left, inner_im_neg_left, inner_im_add_left, inner_im_add_left]
  rw [inner_im_self, inner_im_self, inner_im_skew d x1 x2]
  omega

/-- Closed 4-edge symplectic area identity: if `x₁ + x₂ + x₃ + x₄ = 0`, then
    `sum_{k>j} Im<x_k, x_j> = Im<x₂ + x₃, x₁ + x₂>`. -/
theorem closed_quad_symplectic_sum (d : Nat) (x1 x2 x3 x4 : Fin d → ZGauss)
    (hclosed : ∀ q, x1 q + x2 q + x3 q + x4 q = 0) :
    (inner d x2 x1).im + (inner d x3 x1).im + (inner d x4 x1).im
    + (inner d x3 x2).im + (inner d x4 x2).im + (inner d x4 x3).im
    = (inner d (vadd x2 x3) (vadd x1 x2)).im := by
  have hx4 : x4 = vneg (vadd (vadd x1 x2) x3) := by
    funext q
    have hq := hclosed q
    unfold vneg vadd
    ext
    · have hre := congrArg ZGauss.re hq; simp at hre ⊢; omega
    · have him := congrArg ZGauss.im hq; simp at him ⊢; omega
  rw [hx4]
  simp only [inner_im_neg_left, inner_im_add_left, inner_im_add_right, inner_im_self]
  rw [inner_im_skew d x1 x2, inner_im_skew d x1 x3, inner_im_skew d x2 x3]
  omega

/-- Theorem (Arbitrary-Dimension Symplectic Triangle Isoperimetry, Lemma 3.1 for m = 3):
    For any `x₁, x₂, x₃ ∈ Z[i]^d` with `x₁ + x₂ + x₃ = 0` and integer norms `a, b, c ≥ 0`
    satisfying `normSqVec d x₁ = a^2`, `normSqVec d x₂ = b^2`, `normSqVec d x₃ = c^2`,
    we have the sharp dimension-free bound
    `108 * (sum_{k>j} Im<x_k, x_j>)^2 ≤ (a + b + c)^4`
    (equivalently `|sum_{k>j} Im<x_k, x_j>| ≤ (a+b+c)^2 / (6*sqrt(3)) = L^2 / (2*3*tan(pi/3))`). -/
theorem symplectic_triangle_isoperimetry (d : Nat) (x1 x2 x3 : Fin d → ZGauss)
    (hclosed : ∀ q, x1 q + x2 q + x3 q = 0)
    (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha2 : normSqVec d x1 = a * a)
    (hb2 : normSqVec d x2 = b * b)
    (hc2 : normSqVec d x3 = c * c) :
    108 * ((inner d x2 x1).im + (inner d x3 x1).im + (inner d x3 x2).im) *
          ((inner d x2 x1).im + (inner d x3 x1).im + (inner d x3 x2).im)
      ≤ (a + b + c) * (a + b + c) * (a + b + c) * (a + b + c) := by
  rw [closed_triangle_symplectic_sum d x1 x2 x3 hclosed]
  have hx3 : x3 = vneg (vadd x1 x2) := by
    funext q
    have hq := hclosed q
    unfold vneg vadd
    ext
    · have hre := congrArg ZGauss.re hq; simp at hre ⊢; omega
    · have him := congrArg ZGauss.im hq; simp at him ⊢; omega
  have hnorm3 : normSqVec d x3 = normSqVec d (vadd x1 x2) := by
    rw [hx3]
    unfold normSqVec vneg
    apply sumInt_congr; intro q; unfold ZGauss.normSq; simp; grind
  have hcos : c * c = a * a + b * b + 2 * (inner d x2 x1).re := by
    rw [← hc2, hnorm3, normSq_vadd, ha2, hb2]
  have hcs := cauchy_schwarz_complex d x2 x1
  rw [hb2, ha2] at hcs
  have hheron :
      4 * ((inner d x2 x1).im * (inner d x2 x1).im)
        ≤ (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) := by
    have h1 : 4 * ((inner d x2 x1).re * (inner d x2 x1).re) +
              4 * ((inner d x2 x1).im * (inner d x2 x1).im) ≤ 4 * (b * b * (a * a)) := by
      omega
    have h2 : (2 * (inner d x2 x1).re) * (2 * (inner d x2 x1).re) =
              (c * c - a * a - b * b) * (c * c - a * a - b * b) := by
      have : 2 * (inner d x2 x1).re = c * c - a * a - b * b := by omega
      rw [this]
    have hfac :
        4 * (b * b * (a * a)) - (c * c - a * a - b * b) * (c * c - a * a - b * b)
        = (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) := by
      grind
    have hsq : 4 * ((inner d x2 x1).re * (inner d x2 x1).re) =
               (2 * (inner d x2 x1).re) * (2 * (inner d x2 x1).re) := by grind
    omega
  have hre_sq : (inner d x2 x1).re * (inner d x2 x1).re ≤ (a * b) * (a * b) := by
    have him_nn : 0 ≤ (inner d x2 x1).im * (inner d x2 x1).im := int_sq_nonneg _
    have : b * b * (a * a) = (a * b) * (a * b) := by grind
    omega
  have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
  have hre_le : (inner d x2 x1).re ≤ a * b := int_le_of_sq_le_sq hab hre_sq
  have hre_ge : -(a * b) ≤ (inner d x2 x1).re := by
    have hneg_sq : (-(inner d x2 x1).re) * (-(inner d x2 x1).re) ≤ (a * b) * (a * b) := by
      have : (-(inner d x2 x1).re) * (-(inner d x2 x1).re) = (inner d x2 x1).re * (inner d x2 x1).re := by grind
      omega
    have := int_le_of_sq_le_sq hab hneg_sq
    omega
  have hw : 0 ≤ a + b - c := by
    have hc_le : c * c ≤ (a + b) * (a + b) := by
      have : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by grind
      omega
    have := int_le_of_sq_le_sq (by omega : 0 ≤ a + b) hc_le
    omega
  have hu : 0 ≤ b + c - a := by
    have ha_le : (a - b) * (a - b) ≤ c * c := by
      have : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by grind
      omega
    have := int_le_of_sq_le_sq hc ha_le
    omega
  have hv : 0 ≤ c + a - b := by
    have hb_le : (b - a) * (b - a) ≤ c * c := by
      have : (b - a) * (b - a) = a * a + b * b - 2 * (a * b) := by grind
      omega
    have := int_le_of_sq_le_sq hc hb_le
    omega
  have hamgm := amgm3_cube (b + c - a) (c + a - b) (a + b - c) hu hv hw
  have hsum_uvw : (b + c - a) + (c + a - b) + (a + b - c) = a + b + c := by omega
  rw [hsum_uvw] at hamgm
  have hmul : 27 * ((a + b + c) * (b + c - a) * (c + a - b) * (a + b - c))
      ≤ (a + b + c) * (a + b + c) * (a + b + c) * (a + b + c) := by
    have hL : 0 ≤ a + b + c := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left hamgm hL
    have hrew1 : (a + b + c) * (27 * (b + c - a) * (c + a - b) * (a + b - c)) =
                 27 * ((a + b + c) * (b + c - a) * (c + a - b) * (a + b - c)) := by grind
    have hrew2 : (a + b + c) * ((a + b + c) * (a + b + c) * (a + b + c)) =
                 (a + b + c) * (a + b + c) * (a + b + c) * (a + b + c) := by grind
    omega
  have h108 : 108 * (inner d x2 x1).im * (inner d x2 x1).im =
              27 * (4 * ((inner d x2 x1).im * (inner d x2 x1).im)) := by grind
  omega

end BlockZeno