import Mathlib

namespace TopicsLean.Strata

variable {I : Type*} [Fintype I]

/-- Chapter 4. Each stratum has mass q, share p and means y₀, y₁.
    With a missing arm its arbitrary placeholder mean cancels out. -/
theorem pooled (q p y₀ y₁ a : I → ℝ) (b : ℝ)
    (cell : ∀ i, p i*(y₁ i - a i - b) + (1-p i)*(y₀ i-a i) = 0)
    (treat : ∑ i, q i*p i*(y₁ i-a i-b) = 0)
    (rank : 0 < ∑ i, q i*p i*(1-p i)) :
    b = (∑ i, q i*p i*(1-p i)*(y₁ i-y₀ i)) / ∑ i, q i*p i*(1-p i) := by
  have h (i) : q i*p i*(y₁ i-a i-b) =
      q i*p i*(1-p i)*(y₁ i-y₀ i) - b*(q i*p i*(1-p i)) := by
    linear_combination q i*p i * cell i
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum] at treat
  exact (eq_div_iff rank.ne').mpr (sub_eq_zero.mp treat).symm

/-- In the fully interacted prediction the term multiplying treatment
    beyond its main coefficient is a centered linear combination. -/
theorem linAverage {J : Type*} [Fintype J] (q m : I → ℝ) (x : J → I → ℝ)
    (b : ℝ) (d : J → ℝ) (mass : ∑ i, q i = 1)
    (center : ∀ j, ∑ i, q i*x j i = 0) :
    ∑ i, q i*((m i + b + ∑ j, d j*x j i)-m i) = b := by
  have step (i) : q i*((m i + b + ∑ j, d j*x j i)-m i) =
      q i*b + ∑ j, d j*(q i*x j i) := by
    rw [add_assoc,add_sub_cancel_left,mul_add,Finset.mul_sum]
    simp only [mul_left_comm]
  simp only [step, Finset.sum_add_distrib, ← Finset.sum_mul,mass,one_mul]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum,center]

theorem wrongSign (p k : ℝ) (h : 0 < k) :
    ((1-p)/k < 0 ↔ 1 < p) ∧ (0 < (0-p)/k ↔ p < 0) := by
  rw [div_lt_iff₀ h,lt_div_iff₀ h]
  constructor <;> constructor <;> intro <;> linarith

/-- The equally weighted support 0,1,2. Both linear projection equations
    hold with positive probability for each treatment arm everywhere. -/
theorem positiveOverlap :
    let p : Fin 3 → ℝ := ![1/10,9/10,99/100]
    let x : Fin 3 → ℝ := ![0,1,2]
    let f := fun i => 131/600 + (89/200)*x i
    (∀ i, 0 < p i ∧ p i < 1) ∧ ∑ i, (p i-f i) = 0 ∧
      ∑ i, x i*(p i-f i) = 0 ∧ 1 < f 2 := by
  intro p x f
  constructor
  · intro i
    fin_cases i <;> norm_num [p]
  · norm_num [p,x,f,Fin.sum_univ_succ]
    change (1:ℝ) < 131/600 + 89/200 * 2
    norm_num

/-- Population numbers in the three-stratum example. -/
theorem threeStrata :
    let q : Fin 3 → ℝ := ![2/5,3/10,3/10]
    let p : Fin 3 → ℝ := ![1/2,1/10,9/10]
    let τ : Fin 3 → ℝ := ![1,4,4]
    let w := fun i => q i*p i*(1-p i)
    (∑ i, q i*τ i) = 14/5 ∧
    (∑ i, q i*p i*τ i)/(∑ i, q i*p i) = 14/5 ∧
    (∑ i, q i*(1-p i)*τ i)/(∑ i, q i*(1-p i)) = 14/5 ∧
    (∑ i, w i) = 77/500 ∧ (∑ i, w i*τ i)/(∑ i, w i) = 158/77 ∧
    (158:ℝ)/77 < 14/5 := by
  norm_num [Fin.sum_univ_succ]

/-- The gap depends on how conditional treatment variance covaries
    with the effect. Both can vary and have zero covariance. -/
theorem gap (q v τ : I → ℝ) (T : ℝ)
    (ht : ∑ i, q i*τ i = T) (h : 0 < ∑ i, q i*v i) :
    let V := ∑ i, q i*v i
    (∑ i, q i*v i*τ i)/V - T = (∑ i, q i*(v i-V)*τ i)/V := by
  intro V
  have step (i) : q i*(v i-V)*τ i = q i*v i*τ i - V*(q i*τ i) := by ring
  simp only [step, Finset.sum_sub_distrib, ← Finset.mul_sum,ht]
  rw [sub_div, mul_div_cancel_left₀ T h.ne']

theorem cancellation :
    let p : Fin 3 → ℝ := ![1/2,1/10,9/10]
    let τ : Fin 3 → ℝ := ![2,1,3]
    let v := fun i => p i*(1-p i)
    (v 0 ≠ v 1) ∧ (τ 0 ≠ τ 1) ∧
    (∑ i, v i*τ i)/(∑ i, v i) = (∑ i, τ i)/3 := by
  norm_num [Fin.sum_univ_succ]

end TopicsLean.Strata
