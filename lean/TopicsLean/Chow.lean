import Mathlib

namespace TopicsLean.Chow

/-- Chapter 3. Each row enters its equation's loss. This is a statement
    about point estimates and allows different designs and shared people. -/
theorem separate {A B : Type*} (f : A → ℝ) (g : B → ℝ) (a : A) (b : B) :
    (∀ x y, f a + g b ≤ f x + g y) ↔
      (∀ x, f a ≤ f x) ∧ (∀ y, g b ≤ g y) := by
  constructor
  · intro h
    exact ⟨fun x => le_of_add_le_add_right (h x b),fun y => le_of_add_le_add_left (h a y)⟩
  · rintro ⟨ha,hb⟩ x y
    exact add_le_add (ha x) (hb y)

theorem interacted {A : Type*} [AddCommGroup A] (f g : A → ℝ) (a d : A) :
    (∀ x y, f a + g (a+d) ≤ f x + g (x+y)) ↔
      (∀ x, f a ≤ f x) ∧ (∀ y, g (a+d) ≤ g y) := by
  rw [← separate]
  constructor
  · intro h x y
    simpa using h x (y-x)
  · exact fun h x y => h x (x+y)

variable {I : Type*} [Fintype I]

/-- Cluster score contributions after applying the two inverse bread
    matrices. An absent person has contribution zero in that equation. -/
theorem clusterContrast (s t : I → ℝ) :
    ∑ i, (s i-t i)^2 =
    (∑ i, (s i)^2) + (∑ i, (t i)^2) - 2 * ∑ i, s i*t i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem disjoint (s t : I → ℝ) (h : ∀ i, s i = 0 ∨ t i = 0) :
    ∑ i, (s i-t i)^2 = (∑ i, (s i)^2) + (∑ i, (t i)^2) := by
  have z : ∑ i, s i*t i = 0 := Finset.sum_eq_zero fun i _ => mul_eq_zero.mpr (h i)
  rw [clusterContrast,z,mul_zero,sub_zero]

/-- Effect of the stacked regression's additional degrees-of-freedom
    factor on the single-restriction test statistic. -/
theorem correction (δ V N k : ℝ) :
    δ^2 / (V*((N-1)/(N-k))) = (δ^2/V)*((N-k)/(N-1)) := by
  rw [div_mul_eq_div_div, div_div_eq_mul_div, mul_div_assoc]

/-- The group dummy permits two distinct reference intercepts even
    when the reference code z is itself an observed category. -/
theorem splitFE {C : Type*} (a b : C → ℝ) (z c : C) (s : Bool) :
    (if s then a z else b z) + (a (if s then c else z)-a z) +
      (b (if s then z else c)-b z) = if s then a c else b c := by
  cases s <;> simp

/-- In the other direction every split specification has a separate
    intercept function in each arm. -/
theorem splitToFull {C : Type*} (f g : C → ℝ) (z c : C) (s : Bool) (u v : ℝ) :
    (if s then u else v) + f (if s then c else z) + g (if s then z else c) =
      if s then u + f c + g z else v + f z + g c := by
  cases s <;> rfl

/-- With separate controls and disjoint group instruments the two
    residualized first-stage columns have disjoint support. Each column
    must be nonzero, with no upper bound on the number of instruments. -/
theorem blockRank {K L : Type*} (r : K → ℝ) (s : L → ℝ) :
    (∀ a b : ℝ, (∀ i, a*r i = 0) → (∀ j, b*s j = 0) → a = 0 ∧ b = 0) ↔
    (∃ i, r i ≠ 0) ∧ (∃ j, s j ≠ 0) := by
  constructor
  · intro h
    constructor
    · by_contra! z
      exact one_ne_zero (h 1 0 (by simp [z]) (by simp)).1
    · by_contra! z
      exact one_ne_zero (h 0 1 (by simp) (by simp [z])).2
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩ a b ha hb
    exact ⟨(mul_eq_zero.mp (ha i)).resolve_right hi, (mul_eq_zero.mp (hb j)).resolve_right hj⟩

/-- Common design on the same rows. For each column, the GLS normal
    equations mix two OLS scores via an invertible precision matrix. -/
theorem commonDesign (p q r s t : ℝ) (det : p*r-q^2 ≠ 0) :
    (p*s+q*t = 0 ∧ q*s+r*t = 0) ↔ (s = 0 ∧ t = 0) := by
  constructor
  · rintro ⟨hs,ht⟩
    constructor
    · apply (mul_eq_zero.mp (show (p*r-q^2)*s = 0 from ?_)).resolve_left det
      linear_combination r*hs - q*ht
    · apply (mul_eq_zero.mp (show (p*r-q^2)*t = 0 from ?_)).resolve_left det
      linear_combination p*ht - q*hs
  · rintro ⟨rfl,rfl⟩
    simp

end TopicsLean.Chow
