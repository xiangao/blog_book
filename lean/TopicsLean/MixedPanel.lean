import TopicsLean.Conditional
import TopicsLean.BernoulliFit

namespace TopicsLean.MixedPanel
open Logit BernoulliFit Real

/-- A random slope on deviations can be represented on the raw
    regressor only with the corresponding change in the intercept. -/
theorem slope (a u x m : ℝ) :
    a + u*(x-m) = (a-u*m) + u*x ∧
    (a + u*(x-m) = a + u*x ↔ u = 0 ∨ m = 0) := by
  constructor
  · ring
  · rw [← mul_eq_zero]
    constructor <;> intro h <;> linarith

/-- Fixed random slope law, independent intercept and slope at the
    centered design. The induced random intercept need not be
    independent of the slope and its variance can vary by group. -/
theorem randomShift (m v w : ℝ) :
    (v + w*m^2) + 2*(-w*m)*m + w*m^2 = v ∧
    ∀ x, v + w*(x-m)^2 = (v+w*m^2) + 2*(-w*m)*x + w*x^2 := by
  exact ⟨by ring,fun x => by ring⟩

/-- Five units observed twice at +1 and -1. Four successes are on
    the positive date and one on the negative date. All pairs are
    discordant. The common fixed intercept is zero. -/
noncomputable def pair (a b : ℝ) := prob (a+b) * (1-prob (a-b))
noncomputable def mixed (b : ℝ) := (pair (log 2) b + pair (-log 2) b)/2
noncomputable def joint (b : ℝ) := (mixed b)^4 * mixed (-b)
noncomputable def conditionalLoss (b : ℝ) := loss (4/5) (b-(-b))

theorem conditional (a b : ℝ) :
    pair a b / (pair a b + pair a (-b)) = prob (b-(-b)) := by
  simpa [pair,sub_eq_add_neg,mul_comm] using Conditional.discordance a b (-b)

theorem conditionalMin (b : ℝ) (h : b ≠ log 2) :
    conditionalLoss (log 2) < conditionalLoss b := by
  have f : prob (log 2 - -log 2) = 4/5 := by
    norm_num [prob,sub_neg_eq_add,exp_neg,exp_add,exp_log]
  unfold conditionalLoss
  rw [← f]
  exact population _ _ (by intro e; apply h; linarith)

theorem mixedChange :
    mixed (log 2) = 2/5 ∧ mixed (-log 2) = 1/10 ∧
    mixed (log 3) = 18/35 ∧ mixed (-log 3) = 2/35 ∧
    joint (log 2) < joint (log 3) := by
  norm_num [joint,mixed,pair,prob,sub_eq_add_neg,exp_neg,exp_add,exp_log]

/-- A fixed two-point mixing law changes the likelihood maximizer
    even with no imbalance and exact within centering. -/
theorem noCommon (b : ℝ) (fit : ∀ c, conditionalLoss b ≤ conditionalLoss c) :
    ¬ ∀ c, joint c ≤ joint b := by
  have e : b = log 2 := by
    by_contra ne
    exact (not_le.mpr (conditionalMin b ne)) (fit _)
  rw [e]
  exact fun h => (not_le.mpr mixedChange.2.2.2.2) (h _)

end TopicsLean.MixedPanel
