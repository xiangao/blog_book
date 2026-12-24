import Mathlib

namespace TopicsLean.Contrasts

variable {I : Type*} [Fintype I]

/-- Chapters 6 and 7. The covariance of centered estimates, under a
    finite law q. The same algebra applies to empirical contributions. -/
def cov (q x y : I → ℝ) := ∑ i, q i*x i*y i

theorem difference (q x y : I → ℝ) :
    cov q (y-x) (y-x) = cov q x x + cov q y y - 2*cov q x y := by
  unfold cov
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

theorem contextual (q x y : I → ℝ) :
    cov q x (y-x) = cov q x y - cov q x x := by
  simp only [cov,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

omit [Fintype I] in
/-- Delta method. The gradients share a coefficient covariance matrix.
    Symmetry is needed only for the two cross terms. -/
theorem delta (B : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ)
    (g h : I → ℝ) (symm : B g h = B h g) :
    B (h-g) (h-g) = B g g + B h h - 2*B g h := by
  simp only [map_sub,LinearMap.sub_apply,symm]
  ring

/-- Nonoverlap is sufficient at a common critical value, provided
    the reported covariance respects the Cauchy-Schwarz bound. -/
theorem disjoint (x y sx sy sxy c z : ℝ)
    (hx : 0 ≤ sx) (hy : 0 ≤ sy) (hz : 0 ≤ z) (psd : -(sx*sy) ≤ c)
    (variance : sxy^2 = sx^2 + sy^2 - 2*c)
    (sep : x + z*sx < y - z*sy) :
    z*sxy < y-x := by
  have h : sxy ≤ sx + sy := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h hz]

/-- A valid covariance with unit variances and correlation 7/8 gives
    SE 1/2. The 95% Wald intervals for 0 and 1 overlap at 1/2. -/
theorem overlap :
    (1:ℝ)^2*(1:ℝ)^2 - (7/8)^2 > 0 ∧
    (1/2:ℝ)^2 = 1^2+1^2-2*(7/8) ∧
    |(1/2:ℝ)-0| < 1.96*1 ∧ |(1/2:ℝ)-1| < 1.96*1 ∧
    1.96*(1/2:ℝ) < 1-0 := by norm_num [abs_lt]

/-- Marginalizing the difference and differencing the margins agree
    when both use the same rows and weights. -/
theorem commonRows (q x y : I → ℝ) :
    (∑ i, q i*y i) - (∑ i, q i*x i) = ∑ i, q i*(y i - x i) := by
  simp only [mul_sub, Finset.sum_sub_distrib]

end TopicsLean.Contrasts
