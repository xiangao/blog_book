import TopicsLean.Control

namespace TopicsLean.Control
open Real MeasureTheory ProbabilityTheory Set
open CausalEconometrics.PoissonIV
noncomputable section

def selectedLog (η : ℝ) :=
  0.125 + log (Probit.Φ (η+0.4)) - log (Probit.Φ η)

theorem mills (u : ℝ) : -u < gaussianPDFReal 0 1 u / Probit.Φ u := by
  obtain ⟨d,h,k⟩ := standardNormalScore u
  have t := (standardNormalMillsStrict u).2
  rw [(millsDerivative _ _ _ d (standardNormalCDFDerivative u) k).deriv] at t
  have l := div_pos h k
  unfold Probit.Φ
  by_contra! bad
  exact (not_le.mpr t) (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr l.le) (by linarith))

theorem treatedBound (u : ℝ) : 0.045 - 0.4*u < selectedLog u := by
  have h := (remainder 1 u (Or.inl rfl)).1
  simp only [one_mul,mul_one] at h
  unfold selectedLog
  linarith [mills u]

/-- No choice of intercept, treatment effect and linear response
    residual can implement the selected normal mean for all indices.
    This holds even for the true propensity. -/
theorem notLinear (a b r : ℝ) (p : ℝ → ℝ) (hp : ∀ u, p u ∈ Icc (0:ℝ) 1) :
    ∃ u, a+b+r*(1-p u) < selectedLog u := by
  let u := -(a+b+|r|)/0.4
  obtain ⟨l,h⟩ := hp u
  have le : r*(1-p u) ≤ |r| := calc
    _ ≤ |r| * (1-p u) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    _ ≤ |r| := mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  refine ⟨u,lt_trans ?_ (treatedBound u)⟩
  calc
    _ ≤ a+b+|r| := by linarith
    _ < 0.045-0.4*u := by unfold u; norm_num; linarith

/-- Randomize a binary instrument independently of type.
    Among 60 equally likely units there are 11 always takers,
    15 compliers and 34 never takers. Their structural multipliers
    are 16, 32/15 and 1/2. -/
def take (z : Bool) := (11:ℝ)+(if z then 15 else 0)
def chosen (z : Bool) := (11:ℝ)*16+(if z then 15*(32/15) else 0)
def other (z : Bool) := (34:ℝ)/2+(if z then 0 else 15*(32/15))
def prop (z : Bool) := take z/60
def factor (d : ℝ) (z : Bool) := exp (11/15*log 2 + 4*log 2*(d-prop z))

theorem linearStage (z : Bool) :
    prop z = 11/60 + 1/4*(if z then 1 else 0) ∧ prop false < prop true ∧
    chosen z + other z = 225 ∧
    chosen z/take z > other z/(60-take z) := by
  cases z <;> norm_num [prop,take,chosen,other]

theorem exactResidual (z : Bool) :
    chosen z/take z = factor 1 z ∧ other z/(60-take z) = factor 0 z := by
  have h (n : ℕ) : exp ((n:ℝ)*log 2) = 2^n := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  cases z
  · have t : 11/15*log 2 + 4*log 2*(1-prop false) = (↑(4:ℕ):ℝ)*log 2 := by
      norm_num [prop,take]; ring
    have c : 11/15*log 2 + 4*log 2*(0-prop false) = 0 := by norm_num [prop,take]; ring
    unfold factor
    rw [t,c,h]
    norm_num [chosen,other,take]
  have t : 11/15*log 2 + 4*log 2*(1-prop true) = (↑(3:ℕ):ℝ)*log 2 := by
    norm_num [prop,take]; ring
  have c : 11/15*log 2 + 4*log 2*(0-prop true) = -log 2 := by norm_num [prop,take]; ring
  unfold factor
  rw [t,c,h,exp_neg,exp_log (by norm_num)]
  norm_num [chosen,other,take]

/-- Replacing the multipliers by one keeps every propensity fixed
    and changes the two conditional means. -/
theorem samePropensity (z : Bool) :
    take z/take z = 1 ∧ (60-take z)/(60-take z) = 1 ∧
      factor 1 z ≠ 1 := by
  rw [← (exactResidual z).1]
  cases z <;> norm_num [take,chosen]

end
end TopicsLean.Control
