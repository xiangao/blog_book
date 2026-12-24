import TopicsLean.BernoulliFit
import TopicsLean.Conditional

namespace TopicsLean.TwoDates
open Finset BernoulliFit Logit Real
noncomputable section

/-- The signed index contrast is positive if the higher index
    has the sole success. Write the common shift as u. -/
theorem reflected (t : ℝ) : loss 0 (-t) = loss 1 t := by
  unfold loss
  have e : 1+exp (-t) = (1+exp t)/exp t := by
    rw [exp_neg]
    have := exp_pos t
    field_simp
    ring
  rw [e,log_div (by positivity) (by positivity),log_exp]
  ring

theorem profile (q u : ℝ) :
    2*loss 1 (q/2) ≤ loss 1 (q/2+u) + loss 0 (-q/2+u) := by
  rw [show -q/2+u = -(q/2-u) by ring,reflected]
  by_cases e : u = 0
  · simp [e,two_mul]
  have a := tangent 1 (q/2) (q/2+u) (by intro h; apply e; linarith)
  have b := tangent 1 (q/2) (q/2-u) (by intro h; apply e; linarith)
  linarith

variable {I : Type*} [Fintype I]

def conditional (x : I → ℝ) (b : ℝ) := ∑ i, loss 1 (b*x i)
def full (x : I → ℝ) (b : ℝ) (u : I → ℝ) :=
  ∑ i, (loss 1 (b*x i/2+u i) + loss 0 (-(b*x i)/2+u i))

theorem minimize (x : I → ℝ) (b : ℝ) :
    IsLeast (Set.range (full x b)) (2*conditional x (b/2)) := by
  unfold conditional
  rw [mul_sum]
  constructor
  · refine ⟨0,sum_congr rfl fun i _ => ?_⟩
    simp only [Pi.zero_apply,add_zero,neg_div,reflected,div_mul_eq_mul_div,two_mul]
  rintro _ ⟨u,rfl⟩
  apply sum_le_sum
  intro i _
  rw [div_mul_eq_mul_div]
  exact profile _ _

/-- With two dates, restrict to discordant pairs. Equivalently
    send a common intercept to infinity for a concordant pair.
    All finite profiled optima have twice a conditional slope. -/
theorem doubling (x : I → ℝ) (b : ℝ) :
    (∀ a, conditional x b ≤ conditional x a) ↔
    (∀ c, ∀ u, 2*conditional x b ≤ full x c u) := by
  constructor
  · intro h c u
    exact (mul_le_mul_of_nonneg_left (h (c/2)) (by norm_num : (0:ℝ) ≤ 2)).trans
      ((minimize x c).2 ⟨u,rfl⟩)
  intro h a
  obtain ⟨u,hu⟩ := (minimize x (2*a)).1
  have k := h (2*a) u
  rw [hu,show 2*a/2=a by ring] at k
  linarith

end
end TopicsLean.TwoDates
