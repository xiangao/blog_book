import TopicsLean.Logit

namespace TopicsLean.Conditional
open TopicsLean.Logit Real

theorem positive (x : ℝ) : 0 < prob x ∧ prob x < 1 := by
  unfold prob
  constructor
  · positivity
  · rw [inv_lt_one₀ (by positivity)]
    linarith [exp_pos (-x)]

theorem logisticOdds (x : ℝ) : 1 - prob x = prob x * exp (-x) := by
  unfold prob
  have h : 0 < 1 + exp (-x) := by positivity
  field_simp

/-- Chapters 5 and 10. For conditionally independent binary responses
    with one success in two periods, the conditional probability that
    it occurs first is a logit in the difference of the indices. -/
theorem discordance (a x y : ℝ) :
    let p := prob (a+x)
    let q := prob (a+y)
    p*(1-q)/(p*(1-q)+(1-p)*q) = prob (x-y) := by
  intro p q
  have h : 0 < p*(1-q)+(1-p)*q :=
    add_pos (mul_pos (positive _).1 (sub_pos.mpr (positive _).2))
      (mul_pos (sub_pos.mpr (positive _).2) (positive _).1)
  rw [div_eq_iff h.ne']
  have e : (1-p)*q = p*(1-q)*exp (-(x-y)) := by
    unfold p q
    rw [logisticOdds,logisticOdds]
    have he : exp (-(a+x)) = exp (-(a+y))*exp (-(x-y)) := by
      rw [← exp_add]; congr 1; ring
    rw [he]
    ring
  rw [e]
  linear_combination p*(1-q) * logisticOdds (x-y)

/-- Same two marginal probabilities 3/4 and 1/2. Dependent responses
    can have different conditional odds in discordant pairs. -/
theorem dependence :
    let p₀₀ : ℝ := 1/5
    let p₀₁ : ℝ := 1/20
    let p₁₀ : ℝ := 3/10
    let p₁₁ : ℝ := 9/20
    p₀₀+p₀₁+p₁₀+p₁₁ = 1 ∧ p₁₀+p₁₁ = 3/4 ∧ p₀₁+p₁₁ = 1/2 ∧
      p₁₀/(p₁₀+p₀₁) = 6/7 ∧ (3/4:ℝ)*(1/2)/((3/4)*(1/2)+(1/4)*(1/2)) < 6/7 := by
  norm_num

/-- The fitted conditional probability is invariant to shifting the
    common intercept, while the unconditioned level changes. -/
theorem level (x a b : ℝ) (h : a < b) : prob (a+x) < prob (b+x) := by
  unfold prob
  apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
  gcongr

end TopicsLean.Conditional
