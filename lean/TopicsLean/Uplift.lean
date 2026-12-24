import Mathlib

namespace TopicsLean.Uplift
open Finset
variable {A I Ω : Type*} [Fintype A] [DecidableEq A] [Fintype I] [Fintype Ω]

/-- Chapter 47. One observed outcome at a randomized action. -/
theorem arm (d : A) (p y : A → ℝ) (h : 0 < p d) :
    ∑ a, p a * (if a=d then y a / p a else 0) = y d := by
  simp [mul_ite, mul_div_cancel₀ _ h.ne']

omit [Fintype A] in
/-- Condition on the fitted rule and potential outcomes. Assignments
    may be dependent across the test units. Only the marginal chance
    of a match at each row enters the proof. -/
theorem policy (p : Ω → ℝ) (a : Ω → I → A) (d : I → A)
    (y : I → A → ℝ) (e : I → ℝ)
    (chance : ∀ i, ∑ w, (if a w i = d i then p w else 0) = e i)
    (support : ∀ i, 0 < e i) (n : ℝ) :
    ∑ w, p w * ((∑ i, if a w i = d i then y i (a w i) / e i else 0) / n) =
    (∑ i, y i (d i)) / n := by
  simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  calc
    _ = (∑ w, if a w i = d i then p w else 0) * (y i (d i) / e i) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro w _
      by_cases h : a w i = d i <;> simp [h]
    _ = _ := by rw [chance, mul_div_cancel₀ _ (support i).ne']

omit [Fintype A] in
theorem keep (a d : I → A) (control : A) (w : I → ℝ) :
    ∑ i, (if a i = d i ∨ a i = control then
        (if a i = d i then w i else 0) else 0) =
    ∑ i, (if a i = d i then w i else 0) := by
  apply sum_congr rfl
  intro i _
  by_cases h : a i = d i <;> simp [h]

theorem denominator (s n k : ℝ) (hs : 0 < s) (hk : 0 < k) (h : k < n) :
    s/n < s/k := div_lt_div_of_pos_left hs hk h

/-- One training observation with either potential outcome equal to one.
    Choosing the observed action makes the estimated value twice the truth. -/
theorem adaptive (a : Bool) :
    (if a=a then (1:ℝ)/(1/2) else 0) = 2 ∧ (1:ℝ) < 2 := by norm_num

theorem omitCost (q r t : ℝ) :
    (q*r + (1-q)*t) - q*r = (1-q)*t := by ring

theorem ranking (q r t c : ℝ) (hq : 0 < q) (hq' : q < 1) (h : r > c) (k : t < c) :
    0 < q*(r-c) ∧ q*(r-c)+(1-q)*(t-c) < q*(r-c) := by
  exact ⟨mul_pos hq (sub_pos.mpr h),add_lt_of_neg_right _ (mul_neg_of_pos_of_neg
    (sub_pos.mpr hq') (sub_neg.mpr k))⟩

end TopicsLean.Uplift
