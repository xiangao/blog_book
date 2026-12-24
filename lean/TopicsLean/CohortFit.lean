import TopicsLean.TwoWay
namespace TopicsLean.Staggered
open Finset TopicsLean.Panel
variable {I G T : Type*} [Fintype I] [Nonempty I] [Fintype T] [Fintype G]

omit [Fintype T] in
/-- A cohort of arbitrary size shares an untreated calendar. Removing
    unit intercepts leaves the same date score as using its cell means. -/
theorem cohortScore (y : I → T → ℝ) (a : I → ℝ) (b : T → ℝ) (t : T) :
    (∑ i, (y i t - a i - b t)) =
      (Fintype.card I : ℝ) * (avg (fun i => y i t) - avg a - b t) := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [avg,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_sub,mul_div_cancel₀ _ h]

theorem cohortLoss (y : I → ℝ) (b : ℝ) :
    (∑ i, (y i-b)^2) =
      (∑ i, (y i-avg y)^2) + (Fintype.card I : ℝ)*(avg y-b)^2 := by
  have e (i) : (y i-b)^2 = (y i-avg y)^2 + 2*((y i-avg y)*(avg y-b)) + (avg y-b)^2 := by ring
  simp only [e,sum_add_distrib,← mul_sum,orthogonal,mul_zero,add_zero,sum_const,card_univ,nsmul_eq_mul]

/-- Concentrate out one municipality intercept per unit on a common
    training window. Averaging the solutions gives the cohort intercept. -/
theorem trainIntercept (u y b : T → ℝ) (a : ℝ) (pos : ∑ t, u t ≠ 0) :
    (∑ t, u t*(y t-a-b t)) = 0 ↔
      a = (∑ t, u t*(y t-b t))/(∑ t, u t) := by
  rw [eq_div_iff pos]
  simp_rw [sub_right_comm (y _) a,mul_sub (u _) (_-_) a,sum_sub_distrib,← sum_mul]
  rw [sub_eq_zero,mul_comm _ a,eq_comm]

theorem interceptTransfer (u b : T → ℝ) (y : I → T → ℝ) (a : I → ℝ)
    (fit : ∀ i, ∑ t, u t*(y i t-a i-b t) = 0) :
    ∑ t, u t * (avg (fun i => y i t) - avg a - b t) = 0 := by
  apply (mul_eq_zero.mp (show (Fintype.card I : ℝ) *
    (∑ t, u t * (avg (fun i => y i t) - avg a - b t)) = 0 from ?_)).resolve_left (by positivity)
  rw [mul_sum]
  simp_rw [mul_left_comm (Fintype.card I : ℝ) (u _),← cohortScore y a b, mul_sum]
  rw [sum_comm]
  simp [fit]

/-- Cell means at any omitted cohort/date are fitted by the additive
    component. Each free cell removes its own mean residual. -/
def free (d : G → T → Prop) (v : G → T → ℝ) := ∀ g t, ¬d g t → v g t = 0
noncomputable def loss (n : G → ℝ) (y : G → T → ℝ)
    (a : G → ℝ) (b : T → ℝ) (v : G → T → ℝ) :=
  ∑ g, ∑ t, n g * (y g t - a g - b t - v g t)^2

theorem saturated (d : G → T → Prop) (n : G → ℝ) (y : G → T → ℝ)
    (a : G → ℝ) (b : T → ℝ) (v : G → T → ℝ)
    (pos : ∀ g, 0 ≤ n g) (fit : ∀ g t, d g t → y g t - a g - b t = v g t)
    (unit : ∀ g, ∑ t, (y g t-a g-b t-v g t) = 0)
    (date : ∀ t, ∑ g, n g*(y g t-a g-b t-v g t) = 0)
    (a' : G → ℝ) (b' : T → ℝ) (v' : G → T → ℝ) (f : free d v) (f' : free d v') :
    loss n y a b v ≤ loss n y a' b' v' := by
  let r := fun g t => y g t-a g-b t-v g t
  have z (g t) : r g t * (v g t - v' g t) = 0 := by
    by_cases h : d g t
    · simp [r,fit g t h]
    · simp [f g t h,f' g t h]
  have one (g t) :
      n g*r g t^2 + (2*n g*(a g-a' g))*r g t + 2*(b t-b' t)*(n g*r g t) ≤
      n g*(y g t-a' g-b' t-v' g t)^2 := by
    have h := congrArg (fun u => 2*n g*u) (z g t)
    dsimp only [r] at *
    nlinarith only [h,mul_nonneg (pos g) (sq_nonneg (a g-a' g+(b t-b' t)+(v g t-v' g t)))]
  have h := sum_le_sum (s := univ) fun g _ => sum_le_sum (s := univ) fun t _ => one g t
  simp only [sum_add_distrib,← mul_sum] at h
  have zero : ∑ g, ∑ t, 2*(b t-b' t)*(n g*r g t) = 0 := by
    rw [sum_comm]
    simp only [← mul_sum,r,date,mul_zero,sum_const_zero]
  simp only [zero,r,unit,mul_zero,sum_const_zero,add_zero] at h
  simpa only [loss,← mul_sum] using h

end TopicsLean.Staggered
