module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open Real Finset
namespace TopicsSampling.Frugal
noncomputable section

/-- Up to constants and a common positive factor, a Gaussian sample's
    negative log likelihood depends on its mean squared residual and variance. -/
def loss (m v : ℝ) := log v + m/v

theorem minimum {m v d : ℝ} (hm : 0 < m) (hv : 0 < v) (h : m ≤ d) :
    loss m m ≤ loss d v := by
  have i := log_le_sub_one_of_pos (div_pos hm hv)
  rw [log_div hm.ne' hv.ne'] at i
  unfold loss
  rw [div_self hm.ne']
  linarith [div_le_div_of_nonneg_right h hv.le]

theorem orthogonal {I : Type*} [Fintype I] (u v : I → ℝ)
    (h : ∑ i, u i*v i = 0) :
    ∑ i, u i ^ 2 ≤ ∑ i, (u i-v i) ^ 2 := by
  simp_rw [sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,h,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem likelihood {x y v w dx dy : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) (hw : 0 < w)
    (px : x ≤ dx) (py : y ≤ dy) :
    loss x x + loss y y ≤ loss dx v + loss dy w :=
  add_le_add (minimum hx hv px) (minimum hy hw py)

/-- Recover the intervention scale, correlation and intercept from
    the regression of Y on A and X and a separate Gaussian fit to X. -/
theorem recoverFit (a c d x μ : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    let t := √(w+d^2*v)
    let r := d*√v/t
    (-1) < r ∧ r < 1 ∧
    (c+d*μ)+a+r*t/√v*(x-μ) = c+a+d*x ∧ t^2*(1-r^2) = w := by
  intro t r
  have p : 0 < t := by unfold t; positivity
  have z : t^2 = w+d^2*v := sq_sqrt (by positivity)
  have m : r*t = d*√v := div_mul_cancel₀ _ p.ne'
  have u : t^2*(1-r^2) = w := by
    rw [mul_sub,mul_one,mul_comm (t^2) (r^2),← mul_pow,m,mul_pow,sq_sqrt hv.le,z]
    ring
  have j : 0 < 1-r^2 := pos_of_mul_pos_right (u.symm ▸ hw) (sq_nonneg t)
  refine ⟨by nlinarith [sq_nonneg (r+1)],by nlinarith [sq_nonneg (r-1)],?_,u⟩
  rw [m,mul_div_cancel_right₀ _ (sqrt_pos.mpr hv).ne']
  ring

end
end TopicsSampling.Frugal
