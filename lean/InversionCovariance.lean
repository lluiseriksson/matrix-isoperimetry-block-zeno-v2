/-
  InversionCovariance.lean
  Full all-m formalization of Theorem 8.1 (Exact 1/12 Curvature-Frame Covariance)
  and zero-mean theorem over the symmetric group S_m in standalone Lean 4.36.0
  (zero Mathlib, zero Float, zero sorry, zero custom axioms).
-/
import ExactComplex

namespace BlockZeno

/-- Helper: `Nodup` is preserved by injective `List.map`. -/
private theorem list_nodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {L : List α} (h : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    exact ha (hinj b a hfb ▸ hb)

/-- Helper: `Nodup` for `List.append` of disjoint nodup lists. -/
private theorem list_nodup_append {α : Type} {L1 L2 : List α}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hdisj : ∀ x, x ∈ L1 → x ∉ L2) :
    (L1 ++ L2).Nodup := by
  induction L1 with
  | nil => simpa using h2
  | cons a xs ih =>
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hxs (fun x hx => hdisj x (List.Mem.tail a hx))⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact ha hmem
    · exact hdisj a (List.Mem.head xs) hmem

/-- Helper: `Nodup` for `List.flatMap` with pairwise disjoint nodup fibers. -/
private theorem list_nodup_flatMap {α β : Type} {f : α → List β} {L : List α}
    (hL : L.Nodup)
    (hf : ∀ a ∈ L, (f a).Nodup)
    (hdisj : ∀ a b, a ∈ L → b ∈ L → a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    have ⟨ha, hxs⟩ := List.nodup_cons.mp hL
    rw [List.flatMap_cons]
    refine list_nodup_append (hf a (List.Mem.head xs))
      (ih hxs (fun b hb => hf b (List.Mem.tail a hb))
        (fun b c hb hc => hdisj b c (List.Mem.tail a hb) (List.Mem.tail a hc))) ?_
    intro x hxa hxxs
    rw [List.mem_flatMap] at hxxs
    obtain ⟨b, hb, hxb⟩ := hxxs
    have hab : a ≠ b := fun heq => ha (heq ▸ hb)
    exact hdisj a b (List.Mem.head xs) (List.Mem.tail a hb) hab x hxa hxb

/-- Bijection on `Fin m` representing a permutation in `S_m`. -/
structure Perm (m : Nat) where
  toFun : Fin m → Fin m
  invFun : Fin m → Fin m
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

namespace Perm

theorem ext {m : Nat} {σ τ : Perm m} (h : ∀ i, σ.toFun i = τ.toFun i) : σ = τ := by
  have hfun : σ.toFun = τ.toFun := funext h
  have hinv : σ.invFun = τ.invFun := by
    funext j
    have h1 : σ.toFun (σ.invFun j) = σ.toFun (τ.invFun j) := by
      rw [σ.right_inv, hfun, τ.right_inv]
    have h2 := congrArg σ.invFun h1
    simpa [σ.left_inv] using h2
  cases σ; cases τ
  simp only [mk.injEq]
  exact ⟨hfun, hinv⟩

instance instDecidableEq (m : Nat) : DecidableEq (Perm m) := fun σ τ =>
  if h : ∀ i : Fin m, σ.toFun i = τ.toFun i then
    isTrue (ext h)
  else
    isFalse (fun heq => h (fun i => by rw [heq]))

/-- Identity permutation. -/
def id (m : Nat) : Perm m where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition `(comp σ τ).toFun i = σ.toFun (τ.toFun i)`. -/
def comp {m : Nat} (σ τ : Perm m) : Perm m where
  toFun := fun i => σ.toFun (τ.toFun i)
  invFun := fun i => τ.invFun (σ.invFun i)
  left_inv := fun i => by simp [σ.left_inv, τ.left_inv]
  right_inv := fun i => by simp [σ.right_inv, τ.right_inv]

/-- Inverse permutation. -/
def symm {m : Nat} (σ : Perm m) : Perm m where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

/-- Transposition swapping `a` and `b`. -/
def swap {m : Nat} (a b : Fin m) : Perm m where
  toFun := fun i => if i = a then b else if i = b then a else i
  invFun := fun i => if i = a then b else if i = b then a else i
  left_inv := fun i => by
    by_cases hia : i = a
    · subst hia; simp
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · simp [hia, hib]
  right_inv := fun i => by
    by_cases hia : i = a
    · subst hia; simp
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · simp [hia, hib]

/-- 3-cycle `a ↦ b ↦ c ↦ a` for distinct `a, b, c`. -/
def cyc3 {m : Nat} (a b c : Fin m) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : Perm m where
  toFun := fun i => if i = a then b else if i = b then c else if i = c then a else i
  invFun := fun i => if i = a then c else if i = b then a else if i = c then b else i
  left_inv := fun i => by
    by_cases ha : i = a
    · simp only [ha, ↓reduceIte, hab.symm]
    · by_cases hb : i = b
      · simp only [hb, ↓reduceIte, hab.symm, hca, hbc.symm]
      · by_cases hc : i = c
        · simp only [hc, ↓reduceIte, hca, hbc.symm]
        · simp only [ha, hb, hc, ↓reduceIte]
  right_inv := fun i => by
    by_cases ha : i = a
    · simp only [ha, ↓reduceIte, hca, hbc.symm]
    · by_cases hb : i = b
      · simp only [hb, ↓reduceIte, hab.symm]
      · by_cases hc : i = c
        · simp only [hc, ↓reduceIte, hab.symm, hca, hbc.symm]
        · simp only [ha, hb, hc, ↓reduceIte]

/-- Extend `τ : Perm m` to `Perm (m + 1)` fixing `Fin.last m`. -/
def extend {m : Nat} (τ : Perm m) : Perm (m + 1) where
  toFun := fun i =>
    if h : i.val < m then (τ.toFun ⟨i.val, h⟩).castSucc else Fin.last m
  invFun := fun i =>
    if h : i.val < m then (τ.invFun ⟨i.val, h⟩).castSucc else Fin.last m
  left_inv := fun i => by
    by_cases h : i.val < m
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.isLt, τ.left_inv]
      exact Fin.ext rfl
    · have hi : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
      subst hi
      simp [Fin.val_last]
  right_inv := fun i => by
    by_cases h : i.val < m
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.isLt, τ.right_inv]
      exact Fin.ext rfl
    · have hi : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
      subst hi
      simp [Fin.val_last]

/-- Lift `(k, τ) : Fin (m + 1) × Perm m` to `Perm (m + 1)` with `toFun (last m) = k`. -/
def lift {m : Nat} (k : Fin (m + 1)) (τ : Perm m) : Perm (m + 1) :=
  comp (swap k (Fin.last m)) (extend τ)

theorem lift_last {m : Nat} (k : Fin (m + 1)) (τ : Perm m) :
    (lift k τ).toFun (Fin.last m) = k := by
  simp [lift, comp, extend, swap, Fin.val_last]

theorem lift_injective {m : Nat} {k1 k2 : Fin (m + 1)} {τ1 τ2 : Perm m}
    (h : lift k1 τ1 = lift k2 τ2) : k1 = k2 ∧ τ1 = τ2 := by
  have hk : k1 = k2 := by
    have h1 := congrArg (fun p => p.toFun (Fin.last m)) h
    simpa [lift_last] using h1
  subst hk
  refine ⟨rfl, ext fun i => ?_⟩
  have h1 := congrArg (fun p => (swap k1 (Fin.last m)).toFun (p.toFun i.castSucc)) h
  have hsw : ∀ x, (swap k1 (Fin.last m)).toFun ((swap k1 (Fin.last m)).toFun x) = x :=
    (swap k1 (Fin.last m)).left_inv
  simp only [lift, comp, hsw, extend, Fin.val_castSucc, i.isLt, ↓reduceDIte] at h1
  have hval := congrArg Fin.val h1
  simp only [Fin.val_castSucc] at hval
  exact Fin.ext hval

/-- Restrict any `σ : Perm (m + 1)` to `(k, τ)` such that `lift k τ = σ`. -/
theorem exists_lift {m : Nat} (σ : Perm (m + 1)) :
    ∃ k : Fin (m + 1), ∃ τ : Perm m, lift k τ = σ := by
  let k : Fin (m + 1) := σ.toFun (Fin.last m)
  let ρ : Perm (m + 1) := comp (swap k (Fin.last m)) σ
  have hρ_last : ρ.toFun (Fin.last m) = Fin.last m := by
    simp [ρ, comp, swap, k]
  have hρ_inv_last : ρ.invFun (Fin.last m) = Fin.last m := by
    have := congrArg ρ.invFun hρ_last
    simpa [ρ.left_inv] using this.symm
  have hρ_lt : ∀ i : Fin m, (ρ.toFun i.castSucc).val < m := by
    intro i
    have hne : ρ.toFun i.castSucc ≠ Fin.last m := by
      intro heq
      have h2 : ρ.toFun i.castSucc = ρ.toFun (Fin.last m) := by rw [heq, hρ_last]
      have h3 := congrArg ρ.invFun h2
      simp only [ρ.left_inv] at h3
      have h4 := congrArg Fin.val h3
      simp [Fin.val_last] at h4
      have := i.isLt
      omega
    have hlt := (ρ.toFun i.castSucc).isLt
    have hneVal : (ρ.toFun i.castSucc).val ≠ m := fun hv => hne (Fin.ext (by simp [Fin.val_last, hv]))
    omega
  have hρ_inv_lt : ∀ i : Fin m, (ρ.invFun i.castSucc).val < m := by
    intro i
    have hne : ρ.invFun i.castSucc ≠ Fin.last m := by
      intro heq
      have h2 : ρ.invFun i.castSucc = ρ.invFun (Fin.last m) := by rw [heq, hρ_inv_last]
      have h3 := congrArg ρ.toFun h2
      simp only [ρ.right_inv] at h3
      have h4 := congrArg Fin.val h3
      simp [Fin.val_last] at h4
      have := i.isLt
      omega
    have hlt := (ρ.invFun i.castSucc).isLt
    have hneVal : (ρ.invFun i.castSucc).val ≠ m := fun hv => hne (Fin.ext (by simp [Fin.val_last, hv]))
    omega
  let τ : Perm m := {
    toFun := fun i => ⟨(ρ.toFun i.castSucc).val, hρ_lt i⟩
    invFun := fun i => ⟨(ρ.invFun i.castSucc).val, hρ_inv_lt i⟩
    left_inv := fun i => by
      apply Fin.ext
      have hcast : (⟨(ρ.toFun i.castSucc).val, hρ_lt i⟩ : Fin m).castSucc = ρ.toFun i.castSucc :=
        Fin.ext rfl
      simp only [hcast, ρ.left_inv, Fin.val_castSucc]
    right_inv := fun i => by
      apply Fin.ext
      have hcast : (⟨(ρ.invFun i.castSucc).val, hρ_inv_lt i⟩ : Fin m).castSucc = ρ.invFun i.castSucc :=
        Fin.ext rfl
      simp only [hcast, ρ.right_inv, Fin.val_castSucc]
  }
  refine ⟨k, τ, ext fun i => ?_⟩
  have hsw : ∀ x, (swap k (Fin.last m)).toFun ((swap k (Fin.last m)).toFun x) = x :=
    (swap k (Fin.last m)).left_inv
  by_cases hi : i.val < m
  · have hcast : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
    have hext : (extend τ).toFun i = ρ.toFun i := by
      simp only [extend, hi, ↓reduceDIte]
      apply Fin.ext
      simp only [Fin.val_castSucc, τ, hcast]
    simp only [lift, comp, hext, ρ, hsw]
  · have hlast : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
    subst hlast
    rw [lift_last]

/-- Exhaustive duplicate-free enumeration of all permutations in `S_m`. -/
def allPerms : (m : Nat) → List (Perm m)
  | 0 => [Perm.id 0]
  | m + 1 => (List.finRange (m + 1)).flatMap (fun k => (allPerms m).map (lift k))

theorem allPerms_complete : ∀ (m : Nat) (σ : Perm m), σ ∈ allPerms m
  | 0, σ => by
    have : σ = Perm.id 0 := ext fun i => Fin.elim0 i
    subst this
    simp [allPerms]
  | m + 1, σ => by
    obtain ⟨k, τ, rfl⟩ := exists_lift σ
    simp only [allPerms, List.mem_flatMap, List.mem_map]
    exact ⟨k, List.mem_finRange k, τ, allPerms_complete m τ, rfl⟩

theorem allPerms_nodup : ∀ (m : Nat), (allPerms m).Nodup
  | 0 => by simp [allPerms]
  | m + 1 => by
    have ih := allPerms_nodup m
    simp only [allPerms]
    refine list_nodup_flatMap (List.nodup_finRange (m + 1)) ?_ ?_
    · intro k _
      exact list_nodup_map (fun _ _ h => (lift_injective h).2) ih
    · intro k1 k2 _ _ hne x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      obtain ⟨τ1, _, rfl⟩ := hx1
      obtain ⟨τ2, _, hEq⟩ := hx2
      exact hne (lift_injective hEq).1.symm

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem allPerms_length : ∀ (m : Nat), (allPerms m).length = fact m
  | 0 => rfl
  | m + 1 => by
    simp only [allPerms, List.length_flatMap, List.length_map, allPerms_length m, fact]
    have hsum : ∀ (L : List (Fin (m + 1))), (L.map (fun _ => fact m)).sum = L.length * fact m := by
      intro L
      induction L with
      | nil => simp
      | cons _ xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
        grind
    rw [hsum, List.length_finRange]

end Perm

/-- Sum of an integer function over a list. -/
def sumList {α : Type} (L : List α) (f : α → Int) : Int :=
  match L with
  | [] => 0
  | x :: xs => f x + sumList xs f

theorem sumList_const {α : Type} (L : List α) (c : Int) :
    sumList L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, ih, List.length_cons]
    grind

theorem sumList_add {α : Type} (L : List α) (f g : α → Int) :
    sumList L (fun x => f x + g x) = sumList L f + sumList L g := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; grind

theorem sumList_mul_right {α : Type} (L : List α) (f : α → Int) (c : Int) :
    sumList L (fun x => f x * c) = sumList L f * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; grind

theorem sumList_congr {α : Type} (L : List α) (f g : α → Int) (h : ∀ x, f x = g x) :
    sumList L f = sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumList, h x, ih]

theorem sumList_swap_fin {α : Type} (L : List α) (n : Nat) (f : α → Fin n → Int) :
    sumList L (fun x => sumInt n (fun i => f x i)) =
    sumInt n (fun i => sumList L (fun x => f x i)) := by
  induction n with
  | zero =>
    simp only [sumInt]
    have h0 := sumList_const L 0
    simpa using h0
  | succ n ih =>
    simp only [sumInt, sumList_add, ih]

theorem sumList_erase {α : Type} [DecidableEq α] (L : List α) (a : α) (ha : a ∈ L) (f : α → Int) :
    sumList L f = f a + sumList (L.erase a) f := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [sumList, List.erase_cons_head]
    · have hmem : a ∈ xs := by
        cases ha with
        | head => exact absurd rfl hxa
        | tail _ hm => exact hm
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [sumList, List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, ih hmem]
      omega

theorem sumList_eq_of_nodup_same_mem {α : Type} [DecidableEq α] :
    ∀ (L1 L2 : List α), L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 ↔ x ∈ L2) →
      ∀ (f : α → Int), sumList L1 f = sumList L2 f
  | [], L2, _, _, hmem, f => by
    cases L2 with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List α) := (hmem y).mpr (List.Mem.head ys)
      cases this
  | a :: xs, L2, hnd1, hnd2, hmem, f => by
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd1).2
    have ha_not_xs : a ∉ xs := (List.nodup_cons.mp hnd1).1
    have ha_L2 : a ∈ L2 := (hmem a).mp (List.Mem.head xs)
    have hnd_er : (L2.erase a).Nodup := hnd2.erase a
    have hmem_er : ∀ x, x ∈ xs ↔ x ∈ L2.erase a := by
      intro x
      constructor
      · intro hx
        have hxa : x ≠ a := fun heq => ha_not_xs (heq ▸ hx)
        have hx2 : x ∈ L2 := (hmem x).mp (List.Mem.tail a hx)
        exact (List.mem_erase_of_ne hxa).mpr hx2
      · intro hx
        have hxa : x ≠ a := by
          intro heq; subst heq
          exact (List.Nodup.not_mem_erase hnd2) hx
        have hx2 : x ∈ L2 := List.mem_of_mem_erase hx
        have hx1 : x ∈ a :: xs := (hmem x).mpr hx2
        cases hx1 with
        | head => exact absurd rfl hxa
        | tail _ hm => exact hm
    rw [sumList_erase L2 a ha_L2 f]
    simp only [sumList]
    rw [sumList_eq_of_nodup_same_mem xs (L2.erase a) hnd_xs hnd_er hmem_er f]

theorem sumList_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    sumList (L.map g) f = sumList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumList, ih]

/-- Bijection invariance of summation over `allPerms m`. -/
theorem sumAllPerms_bijection (m : Nat) (g ginv : Perm m → Perm m)
    (hl : ∀ σ, ginv (g σ) = σ) (hr : ∀ σ, g (ginv σ) = σ) (f : Perm m → Int) :
    sumList (Perm.allPerms m) (fun σ => f (g σ)) = sumList (Perm.allPerms m) f := by
  rw [← sumList_map]
  apply sumList_eq_of_nodup_same_mem
  · refine list_nodup_map (fun σ1 σ2 h => ?_) (Perm.allPerms_nodup m)
    have := congrArg ginv h
    simpa [hl] using this
  · exact Perm.allPerms_nodup m
  · intro σ
    constructor
    · intro _; exact Perm.allPerms_complete m σ
    · intro _
      rw [List.mem_map]
      exact ⟨ginv σ, Perm.allPerms_complete m (ginv σ), hr σ⟩

/-- Inversion sign `ε_σ(j, k) ∈ {-1, 0, +1}`:
    `+1` if `j` precedes `k` in `σ`, `-1` if `k` precedes `j`, `0` if `j = k`. -/
def invSign {m : Nat} (σ : Perm m) (j k : Fin m) : Int :=
  if j = k then 0 else if (σ.invFun j).val < (σ.invFun k).val then 1 else -1

theorem invSign_self {m : Nat} (σ : Perm m) (j : Fin m) : invSign σ j j = 0 := by
  simp [invSign]

theorem invSign_skew {m : Nat} (σ : Perm m) (j k : Fin m) :
    invSign σ k j = -(invSign σ j k) := by
  unfold invSign
  by_cases hjk : j = k
  · subst hjk; simp
  · have hkj : k ≠ j := fun h => hjk h.symm
    have hne_pos : (σ.invFun j).val ≠ (σ.invFun k).val := by
      intro hv
      have heq : σ.invFun j = σ.invFun k := Fin.ext hv
      have := congrArg σ.toFun heq
      simp only [σ.right_inv] at this
      exact hjk this
    simp only [hjk, hkj, ↓reduceIte]
    split <;> split <;> omega

theorem invSign_sq {m : Nat} (σ : Perm m) {j k : Fin m} (hjk : j ≠ k) :
    invSign σ j k * invSign σ j k = 1 := by
  unfold invSign
  simp only [hjk, ↓reduceIte]
  split <;> rfl

/-- Label-reindexing action `posAct τ σ = comp τ.symm σ`, so `(posAct τ σ).invFun x = σ.invFun (τ.toFun x)`. -/
def posAct {m : Nat} (τ σ : Perm m) : Perm m :=
  Perm.comp τ.symm σ

theorem posAct_invFun {m : Nat} (τ σ : Perm m) (x : Fin m) :
    (posAct τ σ).invFun x = σ.invFun (τ.toFun x) := rfl

theorem posAct_left_inv {m : Nat} (τ σ : Perm m) :
    posAct τ.symm (posAct τ σ) = σ := by
  apply Perm.ext
  intro i
  simp [posAct, Perm.comp, Perm.symm, τ.right_inv]

theorem posAct_right_inv {m : Nat} (τ σ : Perm m) :
    posAct τ (posAct τ.symm σ) = σ := by
  apply Perm.ext
  intro i
  simp [posAct, Perm.comp, Perm.symm, τ.left_inv]

theorem sumAllPerms_posAct (m : Nat) (τ : Perm m) (f : Perm m → Int) :
    sumList (Perm.allPerms m) (fun σ => f (posAct τ σ)) = sumList (Perm.allPerms m) f :=
  sumAllPerms_bijection m (posAct τ) (posAct τ.symm) (posAct_left_inv τ) (posAct_right_inv τ) f

/-- Zero mean of every inversion sign over `S_m` (for all `m` and all `j, k`). -/
theorem sum_invSign_eq_zero (m : Nat) (j k : Fin m) :
    sumList (Perm.allPerms m) (fun σ => invSign σ j k) = 0 := by
  by_cases hjk : j = k
  · subst hjk
    have h0 := sumList_const (Perm.allPerms m) 0
    simpa [invSign_self] using h0
  · let τ := Perm.swap j k
    have hinv := sumAllPerms_posAct m τ (fun σ => invSign σ j k)
    have hneg : ∀ σ : Perm m, invSign (posAct τ σ) j k = -(invSign σ j k) := by
      intro σ
      have h1 : invSign (posAct τ σ) j k = invSign σ k j := by
        unfold invSign
        simp only [posAct_invFun, τ, Perm.swap, ↓reduceIte, hjk, Ne.symm hjk]
      rw [h1, invSign_skew]
    have hsum_neg : sumList (Perm.allPerms m) (fun σ => invSign (posAct τ σ) j k) =
                    -(sumList (Perm.allPerms m) (fun σ => invSign σ j k)) := by
      rw [sumList_congr _ _ _ hneg]
      have hmul := sumList_mul_left (Perm.allPerms m) (-1) (fun σ => invSign σ j k)
      have hrew : (fun σ => -(invSign σ j k)) = (fun σ => (-1) * invSign σ j k) := by
        funext σ; grind
      rw [hrew, hmul]; grind
    omega

/-- Disjoint pairs are strictly uncorrelated over `S_m` (for all `m`). -/
theorem sum_invSign_disjoint (m : Nat) (a b c d : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    sumList (Perm.allPerms m) (fun σ => invSign σ a b * invSign σ c d) = 0 := by
  let τ := Perm.swap a b
  have hinv := sumAllPerms_posAct m τ (fun σ => invSign σ a b * invSign σ c d)
  have hneg : ∀ σ : Perm m,
      invSign (posAct τ σ) a b * invSign (posAct τ σ) c d = -(invSign σ a b * invSign σ c d) := by
    intro σ
    have h1 : invSign (posAct τ σ) a b = -(invSign σ a b) := by
      have : invSign (posAct τ σ) a b = invSign σ b a := by
        unfold invSign
        simp only [posAct_invFun, τ, Perm.swap, ↓reduceIte, hab, hab.symm]
      rw [this, invSign_skew]
    have h2 : invSign (posAct τ σ) c d = invSign σ c d := by
      unfold invSign
      simp only [posAct_invFun, τ, Perm.swap, hac.symm, hbc.symm, had.symm, hbd.symm, ↓reduceIte]
    rw [h1, h2]
    grind
  have hsum_neg : sumList (Perm.allPerms m) (fun σ => invSign (posAct τ σ) a b * invSign (posAct τ σ) c d) =
                  -(sumList (Perm.allPerms m) (fun σ => invSign σ a b * invSign σ c d)) := by
    rw [sumList_congr _ _ _ hneg]
    have hmul := sumList_mul_left (Perm.allPerms m) (-1) (fun σ => invSign σ a b * invSign σ c d)
    have hrew : (fun σ => -(invSign σ a b * invSign σ c d)) =
                (fun σ => (-1) * (invSign σ a b * invSign σ c d)) := by
      funext σ; grind
    rw [hrew, hmul]; grind
  omega

/-- Pointwise 3-cycle orbit sum identity: for ANY distinct `p, q, r : Nat`,
    `(sgn(p<q)*sgn(p<r)) + (sgn(q<r)*sgn(q<p)) + (sgn(r<p)*sgn(r<q)) = 1`. -/
private theorem triple_order_sum_one (p q r : Nat) (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    (if p < q then (1 : Int) else -1) * (if p < r then 1 else -1) +
    (if q < r then 1 else -1) * (if q < p then 1 else -1) +
    (if r < p then 1 else -1) * (if r < q then 1 else -1) = 1 := by
  split <;> split <;> split <;> split <;> split <;> split <;> omega

/-- Exact `+1/3` shared-vertex correlation over `S_m` (for ALL `m` and distinct `a, b, c`):
    `3 * sum_{σ ∈ S_m} ε_σ(a, b) * ε_σ(a, c) = m!`. -/
theorem sum_invSign_triple_same_first (m : Nat) (a b c : Fin m)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    3 * sumList (Perm.allPerms m) (fun σ => invSign σ a b * invSign σ a c)
      = ((Perm.allPerms m).length : Int) := by
  let τ := Perm.cyc3 a b c hab hbc hca
  let τ2 := Perm.comp τ τ
  have h1 := sumAllPerms_posAct m τ (fun σ => invSign σ a b * invSign σ a c)
  have h2 := sumAllPerms_posAct m τ2 (fun σ => invSign σ a b * invSign σ a c)
  have hpoint : ∀ σ : Perm m,
      invSign σ a b * invSign σ a c +
      invSign (posAct τ σ) a b * invSign (posAct τ σ) a c +
      invSign (posAct τ2 σ) a b * invSign (posAct τ2 σ) a c = 1 := by
    intro σ
    have hτa : τ.toFun a = b := by simp [τ, Perm.cyc3]
    have hτb : τ.toFun b = c := by simp [τ, Perm.cyc3, hab.symm]
    have hτc : τ.toFun c = a := by simp [τ, Perm.cyc3, hca, hbc.symm]
    have hτ2a : τ2.toFun a = c := by simp [τ2, Perm.comp, hτa, hτb]
    have hτ2b : τ2.toFun b = a := by simp [τ2, Perm.comp, hτb, hτc]
    have hτ2c : τ2.toFun c = b := by simp [τ2, Perm.comp, hτc, hτa]
    have hpq : (σ.invFun a).val ≠ (σ.invFun b).val := by
      intro hv; exact hab (by have := congrArg σ.toFun (Fin.ext hv); simpa [σ.right_inv] using this)
    have hqr : (σ.invFun b).val ≠ (σ.invFun c).val := by
      intro hv; exact hbc (by have := congrArg σ.toFun (Fin.ext hv); simpa [σ.right_inv] using this)
    have hrp : (σ.invFun c).val ≠ (σ.invFun a).val := by
      intro hv; exact hca (by have := congrArg σ.toFun (Fin.ext hv); simpa [σ.right_inv] using this)
    unfold invSign
    simp only [posAct_invFun, hτa, hτb, hτc, hτ2a, hτ2b, hτ2c, hab, hca.symm, ↓reduceIte]
    exact triple_order_sum_one _ _ _ hpq hqr hrp
  have hsum :
      sumList (Perm.allPerms m) (fun σ =>
        invSign σ a b * invSign σ a c +
        invSign (posAct τ σ) a b * invSign (posAct τ σ) a c +
        invSign (posAct τ2 σ) a b * invSign (posAct τ2 σ) a c)
      = ((Perm.allPerms m).length : Int) := by
    rw [sumList_congr _ _ _ hpoint]
    simpa using sumList_const (Perm.allPerms m) 1
  rw [sumList_add, sumList_add, h1, h2] at hsum
  omega

/-- Master pair-correlation formula for ANY `j, k, p, q : Fin m`. -/
theorem sum_invSign_pair_general (m : Nat) (j k p q : Fin m) :
    3 * sumList (Perm.allPerms m) (fun σ => invSign σ j k * invSign σ p q) =
      ((Perm.allPerms m).length : Int) *
      (if j = k ∨ p = q then 0
       else if p = j ∧ q = k then 3
       else if p = k ∧ q = j then -3
       else if p = j then 1
       else if p = k then -1
       else if q = j then -1
       else if q = k then 1
       else 0) := by
  by_cases hdeg : j = k ∨ p = q
  · simp only [hdeg, ↓reduceIte, Int.mul_zero]
    rcases hdeg with rfl | rfl
    · have h0 : sumList (Perm.allPerms m) (fun σ => invSign σ j j * invSign σ p q) = 0 := by
        simpa [invSign_self] using sumList_const (Perm.allPerms m) 0
      rw [h0]; rfl
    · have h0 : sumList (Perm.allPerms m) (fun σ => invSign σ j k * invSign σ p p) = 0 := by
        simpa [invSign_self] using sumList_const (Perm.allPerms m) 0
      rw [h0]; rfl
  · have hjk : j ≠ k := fun h => hdeg (Or.inl h)
    have hpq : p ≠ q := fun h => hdeg (Or.inr h)
    simp only [hdeg, ↓reduceIte]
    by_cases h1 : p = j ∧ q = k
    · rcases h1 with ⟨hpj, hqk⟩
      subst hpj; subst hqk
      simp only [true_and, ↓reduceIte]
      have hsq : ∀ σ : Perm m, invSign σ p q * invSign σ p q = 1 := fun σ => invSign_sq σ hpq
      rw [sumList_congr _ _ _ hsq, sumList_const]
      grind
    · simp only [h1, ↓reduceIte]
      by_cases h2 : p = k ∧ q = j
      · rcases h2 with ⟨hpk, hqj⟩
        subst hpk; subst hqj
        simp only [true_and, ↓reduceIte]
        have hsq : ∀ σ : Perm m, invSign σ q p * invSign σ p q = -1 := by
          intro σ; rw [invSign_skew σ q p]
          have := invSign_sq σ hpq.symm; grind
        rw [sumList_congr _ _ _ hsq, sumList_const]
        grind
      · simp only [h2, ↓reduceIte]
        by_cases hpj : p = j
        · subst hpj
          have hqk : q ≠ k := fun h => h1 ⟨rfl, h⟩
          simp only [↓reduceIte]
          have := sum_invSign_triple_same_first m p k q hjk hqk.symm hpq.symm
          omega
        · simp only [hpj, ↓reduceIte]
          by_cases hpk : p = k
          · subst hpk
            have hqj : q ≠ j := fun h => h2 ⟨rfl, h⟩
            simp only [↓reduceIte]
            have hskew : ∀ σ : Perm m, invSign σ j p * invSign σ p q = -(invSign σ p j * invSign σ p q) := by
              intro σ; rw [invSign_skew σ j p]; grind
            rw [sumList_congr _ _ _ hskew]
            have hmul := sumList_mul_left (Perm.allPerms m) (-1) (fun σ => invSign σ p j * invSign σ p q)
            have htr := sum_invSign_triple_same_first m p j q hjk.symm hqj.symm hpq.symm
            have hneg_sum : sumList (Perm.allPerms m) (fun σ => -(invSign σ p j * invSign σ p q)) =
                            -(sumList (Perm.allPerms m) (fun σ => invSign σ p j * invSign σ p q)) := by
              have : (fun σ => -(invSign σ p j * invSign σ p q)) =
                     (fun σ => (-1) * (invSign σ p j * invSign σ p q)) := by funext σ; grind
              rw [this, hmul]; grind
            rw [hneg_sum]
            omega
          · simp only [hpk, ↓reduceIte]
            by_cases hqj : q = j
            · subst hqj
              simp only [↓reduceIte]
              have hskew : ∀ σ : Perm m, invSign σ q k * invSign σ p q = -(invSign σ q k * invSign σ q p) := by
                intro σ; rw [invSign_skew σ q p]; grind
              rw [sumList_congr _ _ _ hskew]
              have hmul := sumList_mul_left (Perm.allPerms m) (-1) (fun σ => invSign σ q k * invSign σ q p)
              have htr := sum_invSign_triple_same_first m q k p hjk (Ne.symm hpk) hpq
              have hneg_sum : sumList (Perm.allPerms m) (fun σ => -(invSign σ q k * invSign σ q p)) =
                              -(sumList (Perm.allPerms m) (fun σ => invSign σ q k * invSign σ q p)) := by
                have : (fun σ => -(invSign σ q k * invSign σ q p)) =
                       (fun σ => (-1) * (invSign σ q k * invSign σ q p)) := by funext σ; grind
                rw [this, hmul]; grind
              rw [hneg_sum]
              omega
            · simp only [hqj, ↓reduceIte]
              by_cases hqk : q = k
              · subst hqk
                simp only [↓reduceIte]
                have hskew : ∀ σ : Perm m, invSign σ j q * invSign σ p q = invSign σ q j * invSign σ q p := by
                  intro σ; rw [invSign_skew σ j q, invSign_skew σ q p]; grind
                rw [sumList_congr _ _ _ hskew]
                have htr := sum_invSign_triple_same_first m q j p hjk.symm (Ne.symm hpj) hpq
                omega
              · simp only [hqk, ↓reduceIte, Int.mul_zero]
                have hdisj := sum_invSign_disjoint m j k p q hjk
                  (fun h => hpj h.symm) (fun h => hqj h.symm)
                  (fun h => hpk h.symm) (fun h => hqk h.symm)
                rw [hdisj]
                rfl

/-- Helper: Kronecker-delta sum over `Fin n`. -/
private theorem sumInt_delta (n : Nat) (a : Fin n) (f : Fin n → Int) :
    sumInt n (fun i => (if i = a then (1 : Int) else 0) * f i) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [sumInt]
    by_cases ha : a = Fin.last n
    · subst ha
      have h0 : sumInt n (fun i => (if i.castSucc = Fin.last n then (1 : Int) else 0) * f i.castSucc) = 0 := by
        have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := by
          intro i heq
          have := congrArg Fin.val heq
          simp [Fin.val_last] at this
          have := i.isLt; omega
        have hcongr : sumInt n (fun i => (if i.castSucc = Fin.last n then (1 : Int) else 0) * f i.castSucc) =
                      sumInt n (fun _ => 0) :=
          sumInt_congr n _ _ (fun i => by simp [hne i])
        rw [hcongr, sumInt_zero]
      rw [h0]; simp
    · have hlt : a.val < n := by
        have := a.isLt
        have hne : a.val ≠ n := fun hv => ha (Fin.ext (by simp [Fin.val_last, hv]))
        omega
      let a' : Fin n := ⟨a.val, hlt⟩
      have ha' : a'.castSucc = a := Fin.ext rfl
      have hlast : Fin.last n ≠ a := fun h => ha h.symm
      simp only [hlast, ↓reduceIte, Int.zero_mul, Int.add_zero]
      have heq : ∀ i : Fin n, (i.castSucc = a) ↔ (i = a') := by
        intro i; rw [← ha']
        constructor
        · intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castSucc] at hv
          exact Fin.ext hv
        · intro h; rw [h]
      have hcongr : sumInt n (fun i => (if i.castSucc = a then (1 : Int) else 0) * f i.castSucc) =
                    sumInt n (fun i => (if i = a' then (1 : Int) else 0) * f i.castSucc) :=
        sumInt_congr n _ _ (fun i => by simp [heq i])
      rw [hcongr, ih a' (fun i => f i.castSucc), ha']

/-- Pure weight decomposition for distinct `j ≠ k` and any `p, q : Fin m`. -/
private theorem weight_split {m : Nat} (j k p q : Fin m) (hjk : j ≠ k) :
    (if j = k ∨ p = q then (0 : Int)
     else if p = j ∧ q = k then 3
     else if p = k ∧ q = j then -3
     else if p = j then 1
     else if p = k then -1
     else if q = j then -1
     else if q = k then 1
     else 0) =
    ((if p = j ∧ q = k then (1 : Int) else 0) - (if p = k ∧ q = j then 1 else 0))
    + ((if p = j then 1 else 0) - (if p = k then 1 else 0))
    + ((if q = k then 1 else 0) - (if q = j then 1 else 0)) := by
  by_cases hpj : p = j
  · subst hpj
    by_cases hqk : q = k
    · subst hqk; simp [hjk, Ne.symm hjk]
    · by_cases hqp : q = p
      · subst hqp; simp [hjk]
      · simp [hjk, hqk, hqp, Ne.symm hqp]
  · by_cases hpk : p = k
    · subst hpk
      by_cases hqj : q = j
      · subst hqj; simp [hjk, Ne.symm hjk]
      · by_cases hqp : q = p
        · subst hqp; simp [hjk, Ne.symm hjk]
        · simp [hjk, Ne.symm hjk, hqj, hqp, Ne.symm hqp]
    · by_cases hqj : q = j
      · subst hqj; simp [hjk, hpj, hpk]
      · by_cases hqk : q = k
        · subst hqk; simp [hjk, hpj, hpk, hqj]
        · by_cases hpq : p = q
          · subst hpq; simp [hpj, hpk]
          · simp [hjk, hpj, hpk, hqj, hqk, hpq]

/-- Evaluation of the inner `(p, q)` sum for fixed `(j, k)` using antisymmetry and vertex balance of `d`. -/
private theorem inner_balance_eval (m : Nat) (d : Fin m → Fin m → Int)
    (hd_skew : ∀ a b, d b a = -d a b)
    (hd_bal : ∀ a, sumInt m (fun b => d a b) = 0)
    (j k : Fin m) :
    sumInt m (fun p => sumInt m (fun q =>
      (if j = k ∨ p = q then 0
       else if p = j ∧ q = k then 3
       else if p = k ∧ q = j then -3
       else if p = j then 1
       else if p = k then -1
       else if q = j then -1
       else if q = k then 1
       else 0) * d p q)) = 2 * d j k := by
  have hd_diag : ∀ a, d a a = 0 := fun a => by have := hd_skew a a; omega
  by_cases hjk : j = k
  · subst hjk
    simp only [true_or, ↓reduceIte, Int.zero_mul, sumInt_zero, hd_diag, Int.mul_zero]
  · have hsplit : ∀ p q : Fin m,
        (if j = k ∨ p = q then (0 : Int)
         else if p = j ∧ q = k then 3
         else if p = k ∧ q = j then -3
         else if p = j then 1
         else if p = k then -1
         else if q = j then -1
         else if q = k then 1
         else 0) * d p q =
        ((if p = j ∧ q = k then (1 : Int) else 0) * d p q
         - (if p = k ∧ q = j then 1 else 0) * d p q)
        + ((if p = j then 1 else 0) * d p q - (if p = k then 1 else 0) * d p q)
        + ((if q = k then 1 else 0) * d p q - (if q = j then 1 else 0) * d p q) := by
      intro p q
      rw [weight_split j k p q hjk]
      grind
    have hrew : sumInt m (fun p => sumInt m (fun q =>
        (if j = k ∨ p = q then (0 : Int)
         else if p = j ∧ q = k then 3
         else if p = k ∧ q = j then -3
         else if p = j then 1
         else if p = k then -1
         else if q = j then -1
         else if q = k then 1
         else 0) * d p q)) =
      sumInt m (fun p => sumInt m (fun q =>
        ((if p = j ∧ q = k then (1 : Int) else 0) * d p q
         - (if p = k ∧ q = j then 1 else 0) * d p q)
        + ((if p = j then 1 else 0) * d p q - (if p = k then 1 else 0) * d p q)
        + ((if q = k then 1 else 0) * d p q - (if q = j then 1 else 0) * d p q))) := by
      apply sumInt_congr; intro p; apply sumInt_congr; intro q; exact hsplit p q
    rw [hrew]
    have hd_bal_col : ∀ b, sumInt m (fun a => d a b) = 0 := by
      intro b
      have h1 : sumInt m (fun a => d a b) = sumInt m (fun a => -(d b a)) :=
        sumInt_congr m _ _ (fun a => by have := hd_skew a b; omega)
      rw [h1, sumInt_neg, hd_bal b]; rfl
    have hsplit1 : ∀ p, sumInt m (fun q =>
        ((if p = j ∧ q = k then (1 : Int) else 0) * d p q
         - (if p = k ∧ q = j then 1 else 0) * d p q)
        + ((if p = j then 1 else 0) * d p q - (if p = k then 1 else 0) * d p q)
        + ((if q = k then 1 else 0) * d p q - (if q = j then 1 else 0) * d p q))
      = (sumInt m (fun q => (if p = j ∧ q = k then (1 : Int) else 0) * d p q)
         - sumInt m (fun q => (if p = k ∧ q = j then (1 : Int) else 0) * d p q))
        + (sumInt m (fun q => (if p = j then (1 : Int) else 0) * d p q)
           - sumInt m (fun q => (if p = k then (1 : Int) else 0) * d p q))
        + (sumInt m (fun q => (if q = k then (1 : Int) else 0) * d p q)
           - sumInt m (fun q => (if q = j then (1 : Int) else 0) * d p q)) := by
      intro p
      rw [sumInt_add, sumInt_add, sumInt_sub, sumInt_sub, sumInt_sub]
    rw [sumInt_congr m _ _ hsplit1]
    rw [sumInt_add, sumInt_add, sumInt_sub, sumInt_sub, sumInt_sub]
    have t1 : sumInt m (fun p => sumInt m (fun q => (if p = j ∧ q = k then (1 : Int) else 0) * d p q)) = d j k := by
      have hinner : ∀ p, sumInt m (fun q => (if p = j ∧ q = k then (1 : Int) else 0) * d p q) =
                         (if p = j then (1 : Int) else 0) * d p k := by
        intro p
        by_cases hpj : p = j
        · subst hpj; simp [sumInt_delta m k (fun q => d p q)]
        · simp [hpj, sumInt_zero]
      rw [sumInt_congr m _ _ hinner, sumInt_delta m j (fun p => d p k)]
    have t2 : sumInt m (fun p => sumInt m (fun q => (if p = k ∧ q = j then (1 : Int) else 0) * d p q)) = -d j k := by
      have hinner : ∀ p, sumInt m (fun q => (if p = k ∧ q = j then (1 : Int) else 0) * d p q) =
                         (if p = k then (1 : Int) else 0) * d p j := by
        intro p
        by_cases hpk : p = k
        · subst hpk; simp [sumInt_delta m j (fun q => d p q)]
        · simp [hpk, sumInt_zero]
      rw [sumInt_congr m _ _ hinner, sumInt_delta m k (fun p => d p j), hd_skew j k]
    have t3 : sumInt m (fun p => sumInt m (fun q => (if p = j then (1 : Int) else 0) * d p q)) = 0 := by
      have hinner : ∀ p, sumInt m (fun q => (if p = j then (1 : Int) else 0) * d p q) =
                         (if p = j then (1 : Int) else 0) * sumInt m (fun q => d p q) := by
        intro p; rw [sumInt_mul_left]
      rw [sumInt_congr m _ _ hinner, sumInt_delta m j (fun p => sumInt m (fun q => d p q)), hd_bal j]
    have t4 : sumInt m (fun p => sumInt m (fun q => (if p = k then (1 : Int) else 0) * d p q)) = 0 := by
      have hinner : ∀ p, sumInt m (fun q => (if p = k then (1 : Int) else 0) * d p q) =
                         (if p = k then (1 : Int) else 0) * sumInt m (fun q => d p q) := by
        intro p; rw [sumInt_mul_left]
      rw [sumInt_congr m _ _ hinner, sumInt_delta m k (fun p => sumInt m (fun q => d p q)), hd_bal k]
    have t5 : sumInt m (fun p => sumInt m (fun q => (if q = k then (1 : Int) else 0) * d p q)) = 0 := by
      have hinner : ∀ p, sumInt m (fun q => (if q = k then (1 : Int) else 0) * d p q) = d p k :=
        fun p => sumInt_delta m k (fun q => d p q)
      rw [sumInt_congr m _ _ hinner, hd_bal_col k]
    have t6 : sumInt m (fun p => sumInt m (fun q => (if q = j then (1 : Int) else 0) * d p q)) = 0 := by
      have hinner : ∀ p, sumInt m (fun q => (if q = j then (1 : Int) else 0) * d p q) = d p j :=
        fun p => sumInt_delta m j (fun q => d p q)
      rw [sumInt_congr m _ _ hinner, hd_bal_col j]
    rw [t1, t2, t3, t4, t5, t6]
    omega

/-- Ordered-pair geometric curvature functional `H2 σ = ∑_{j < k} ε_σ(j, k) c(j, k) = 2 ⟨H_σ, u⟩`. -/
def geomCurvHalf (m : Nat) (c : Fin m → Fin m → Int) (σ : Perm m) : Int :=
  sumInt m (fun j => sumInt m (fun k => if j.val < k.val then invSign σ j k * c j k else 0))

/-- Full double-sum geometric curvature functional `H4 σ = ∑_{j, k} ε_σ(j, k) c(j, k) = 2 H2 σ = 4 ⟨H_σ, u⟩`. -/
def geomCurvDouble (m : Nat) (c : Fin m → Fin m → Int) (σ : Perm m) : Int :=
  sumInt m (fun j => sumInt m (fun k => invSign σ j k * c j k))

theorem geomCurvDouble_eq_two_mul_half (m : Nat) (c : Fin m → Fin m → Int)
    (hc_skew : ∀ j k, c k j = -c j k) (σ : Perm m) :
    geomCurvDouble m c σ = 2 * geomCurvHalf m c σ := by
  unfold geomCurvDouble geomCurvHalf
  have hsplit : ∀ j k : Fin m,
      invSign σ j k * c j k =
      (if j.val < k.val then invSign σ j k * c j k else 0) +
      (if k.val < j.val then invSign σ j k * c j k else 0) := by
    intro j k
    by_cases h1 : j.val < k.val
    · have h2 : ¬(k.val < j.val) := by omega
      simp [h1, h2]
    · by_cases h2 : k.val < j.val
      · simp [h1, h2]
      · have hjk : j = k := Fin.ext (by omega)
        subst hjk
        simp [invSign_self]
  have h1 : sumInt m (fun j => sumInt m (fun k => invSign σ j k * c j k)) =
            sumInt m (fun j => sumInt m (fun k => if j.val < k.val then invSign σ j k * c j k else 0)) +
            sumInt m (fun j => sumInt m (fun k => if k.val < j.val then invSign σ j k * c j k else 0)) := by
    have hcongr : sumInt m (fun j => sumInt m (fun k => invSign σ j k * c j k)) =
                  sumInt m (fun j => sumInt m (fun k =>
                    (if j.val < k.val then invSign σ j k * c j k else 0) +
                    (if k.val < j.val then invSign σ j k * c j k else 0))) := by
      apply sumInt_congr; intro j; apply sumInt_congr; intro k; exact hsplit j k
    rw [hcongr]
    rw [sumInt_congr m _ _ (fun j => sumInt_add m _ _), sumInt_add]
  have h2 : sumInt m (fun j => sumInt m (fun k => if k.val < j.val then invSign σ j k * c j k else 0)) =
            sumInt m (fun j => sumInt m (fun k => if j.val < k.val then invSign σ j k * c j k else 0)) := by
    rw [sumInt_swap]
    apply sumInt_congr; intro k; apply sumInt_congr; intro j
    by_cases h : k.val < j.val
    · simp only [h, ↓reduceIte]
      rw [invSign_skew σ k j, hc_skew k j]; grind
    · simp [h]
  rw [h1, h2]
  omega

theorem double_frame_eq_two_mul_upper (m : Nat) (c d : Fin m → Fin m → Int)
    (hc_skew : ∀ j k, c k j = -c j k) (hd_skew : ∀ j k, d k j = -d j k) :
    sumInt m (fun j => sumInt m (fun k => c j k * d j k)) =
    2 * sumInt m (fun j => sumInt m (fun k => if j.val < k.val then c j k * d j k else 0)) := by
  have hc_diag : ∀ j, c j j = 0 := fun j => by have := hc_skew j j; omega
  have hsplit : ∀ j k : Fin m,
      c j k * d j k =
      (if j.val < k.val then c j k * d j k else 0) +
      (if k.val < j.val then c j k * d j k else 0) := by
    intro j k
    by_cases h1 : j.val < k.val
    · have h2 : ¬(k.val < j.val) := by omega
      simp [h1, h2]
    · by_cases h2 : k.val < j.val
      · simp [h1, h2]
      · have hjk : j = k := Fin.ext (by omega)
        subst hjk
        simp [hc_diag]
  have h1 : sumInt m (fun j => sumInt m (fun k => c j k * d j k)) =
            sumInt m (fun j => sumInt m (fun k => if j.val < k.val then c j k * d j k else 0)) +
            sumInt m (fun j => sumInt m (fun k => if k.val < j.val then c j k * d j k else 0)) := by
    have hcongr : sumInt m (fun j => sumInt m (fun k => c j k * d j k)) =
                  sumInt m (fun j => sumInt m (fun k =>
                    (if j.val < k.val then c j k * d j k else 0) +
                    (if k.val < j.val then c j k * d j k else 0))) := by
      apply sumInt_congr; intro j; apply sumInt_congr; intro k; exact hsplit j k
    rw [hcongr]
    rw [sumInt_congr m _ _ (fun j => sumInt_add m _ _), sumInt_add]
  have h2 : sumInt m (fun j => sumInt m (fun k => if k.val < j.val then c j k * d j k else 0)) =
            sumInt m (fun j => sumInt m (fun k => if j.val < k.val then c j k * d j k else 0)) := by
    rw [sumInt_swap]
    apply sumInt_congr; intro k; apply sumInt_congr; intro j
    by_cases h : k.val < j.val
    · simp only [h, ↓reduceIte, hc_skew k j, hd_skew k j]; grind
    · simp [h]
  rw [h1, h2]
  omega

/-- Theorem 8.1a (Exact Zero Mean for ALL `m`):
    `sum_{σ ∈ S_m} H_σ = 0` for any curvature family. -/
theorem curvature_mean_zero_all_m (m : Nat) (c : Fin m → Fin m → Int) :
    sumList (Perm.allPerms m) (fun σ => geomCurvHalf m c σ) = 0 := by
  unfold geomCurvHalf
  rw [sumList_swap_fin]
  have hzero : ∀ j : Fin m,
      sumList (Perm.allPerms m) (fun σ => sumInt m (fun k => if j.val < k.val then invSign σ j k * c j k else 0)) = 0 := by
    intro j
    rw [sumList_swap_fin]
    have hinner : ∀ k : Fin m,
        sumList (Perm.allPerms m) (fun σ => if j.val < k.val then invSign σ j k * c j k else 0) = 0 := by
      intro k
      by_cases hjk : j.val < k.val
      · simp only [hjk, ↓reduceIte]
        rw [sumList_mul_right, sum_invSign_eq_zero, Int.zero_mul]
      · simp only [hjk, ↓reduceIte]
        simpa using sumList_const (Perm.allPerms m) 0
    rw [sumInt_congr m _ _ hinner, sumInt_zero]
  rw [sumInt_congr m _ _ hzero, sumInt_zero]

/-- Theorem 8.1b (Exact 1/12 Curvature-Frame Covariance for ALL `m` and ALL balanced families):
    With `H2 σ = 2 ⟨H_σ, u⟩ = ∑_{j<k} ε_σ(j, k) c(j, k)` and `K2 σ = 2 ⟨H_σ, v⟩ = ∑_{j<k} ε_σ(j, k) d(j, k)`,
    we prove unconditionally for EVERY `m : Nat` and EVERY antisymmetric vertex-balanced `c, d`:
    `3 * sum_{σ ∈ S_m} H2(σ) * K2(σ) = m! * sum_{j < k} c(j, k) * d(j, k)`,
    which upon dividing by `12 * m!` is identically
    `E_σ[⟨H_σ, u⟩ ⟨H_σ, v⟩] = (1/12) * sum_{j < k} ⟨C_jk, u⟩ ⟨C_jk, v⟩`. -/
theorem curvature_frame_covariance_all_m (m : Nat) (c d : Fin m → Fin m → Int)
    (hc_skew : ∀ j k, c k j = -c j k)
    (hd_skew : ∀ j k, d k j = -d j k)
    (hd_bal : ∀ j, sumInt m (fun k => d j k) = 0) :
    3 * sumList (Perm.allPerms m) (fun σ => geomCurvHalf m c σ * geomCurvHalf m d σ)
      = (Perm.fact m : Int) * sumInt m (fun j => sumInt m (fun k => if j.val < k.val then c j k * d j k else 0)) := by
  have hdouble :
      3 * sumList (Perm.allPerms m) (fun σ => geomCurvDouble m c σ * geomCurvDouble m d σ) =
      2 * ((Perm.allPerms m).length : Int) * sumInt m (fun j => sumInt m (fun k => c j k * d j k)) := by
    have hexp : ∀ σ : Perm m,
        geomCurvDouble m c σ * geomCurvDouble m d σ =
        sumInt m (fun j => sumInt m (fun k => sumInt m (fun p => sumInt m (fun q =>
          (invSign σ j k * invSign σ p q) * (c j k * d p q))))) := by
      intro σ
      unfold geomCurvDouble
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro j
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro k
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro p
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro q
      grind
    rw [sumList_congr _ _ _ hexp]
    rw [sumList_swap_fin, ← sumInt_mul_left]
    have hstep1 : ∀ j : Fin m,
        3 * sumList (Perm.allPerms m) (fun σ =>
          sumInt m (fun k => sumInt m (fun p => sumInt m (fun q =>
            (invSign σ j k * invSign σ p q) * (c j k * d p q))))) =
        2 * ((Perm.allPerms m).length : Int) * sumInt m (fun k => c j k * d j k) := by
      intro j
      rw [sumList_swap_fin, ← sumInt_mul_left]
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro k
      rw [sumList_swap_fin, ← sumInt_mul_left]
      have hinner_p : ∀ p : Fin m,
          3 * sumList (Perm.allPerms m) (fun σ =>
            sumInt m (fun q => (invSign σ j k * invSign σ p q) * (c j k * d p q))) =
          ((Perm.allPerms m).length : Int) * c j k * sumInt m (fun q =>
            (if j = k ∨ p = q then (0 : Int)
             else if p = j ∧ q = k then 3
             else if p = k ∧ q = j then -3
             else if p = j then 1
             else if p = k then -1
             else if q = j then -1
             else if q = k then 1
             else 0) * d p q) := by
        intro p
        rw [sumList_swap_fin, ← sumInt_mul_left, ← sumInt_mul_left]
        apply sumInt_congr; intro q
        rw [sumList_mul_right]
        have hpair := sum_invSign_pair_general m j k p q
        have hassoc : 3 * (sumList (Perm.allPerms m) (fun σ => invSign σ j k * invSign σ p q) * (c j k * d p q)) =
                      (3 * sumList (Perm.allPerms m) (fun σ => invSign σ j k * invSign σ p q)) * (c j k * d p q) := by
          grind
        rw [hassoc, hpair]
        grind
      rw [sumInt_congr m _ _ hinner_p]
      rw [sumInt_mul_left, inner_balance_eval m d hd_skew hd_bal j k]
      grind
    rw [sumInt_congr m _ _ hstep1, sumInt_mul_left]
  have hLHS :
      sumList (Perm.allPerms m) (fun σ => geomCurvDouble m c σ * geomCurvDouble m d σ) =
      4 * sumList (Perm.allPerms m) (fun σ => geomCurvHalf m c σ * geomCurvHalf m d σ) := by
    have h4 : ∀ σ : Perm m,
        geomCurvDouble m c σ * geomCurvDouble m d σ =
        4 * (geomCurvHalf m c σ * geomCurvHalf m d σ) := by
      intro σ
      rw [geomCurvDouble_eq_two_mul_half m c hc_skew σ, geomCurvDouble_eq_two_mul_half m d hd_skew σ]
      grind
    rw [sumList_congr _ _ _ h4, sumList_mul_left]
  rw [hLHS, double_frame_eq_two_mul_upper m c d hc_skew hd_skew, Perm.allPerms_length m] at hdouble
  have hcancel :
      4 * (3 * sumList (Perm.allPerms m) (fun σ => geomCurvHalf m c σ * geomCurvHalf m d σ)) =
      4 * ((Perm.fact m : Int) * sumInt m (fun j => sumInt m (fun k => if j.val < k.val then c j k * d j k else 0))) := by
    grind
  omega

end BlockZeno
