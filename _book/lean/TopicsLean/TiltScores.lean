import TopicsLean.JointScore
import TopicsLean.Matching

namespace TopicsLean.TiltScores
open Finset Real

variable {I K : Type*} [Fintype I] [Fintype K]

/-- The weighted outcome equations include every feature that
    appears in the slope of the log weights. -/
theorem cancel (w e : I → ℝ) (x : I → K → ℝ) (b : K → ℝ)
    (ols : ∀ k, ∑ i, w i * e i * x i k = 0) :
    ∑ i, w i * e i * (∑ k, b k*x i k) = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  simp_rw [mul_left_comm (w _ * e _) (b k),← mul_sum,ols,mul_zero]

/-- With the target mean reproduced, perturbing the exponential tilt
    has zero first-order effect on the weighted residual sum. -/
theorem tilt (a e : I → ℝ) (x : I → K → ℝ) (b : K → ℝ)
    (ols : ∀ k, ∑ i, exp (a i) * e i * x i k = 0) :
    HasDerivAt (fun t : ℝ => ∑ i, exp (a i+t*(∑ k, b k*x i k))*e i) 0 0 := by
  have d : HasDerivAt (fun t : ℝ => ∑ i, exp (a i+t*(∑ k, b k*x i k))*e i)
      (∑ i, exp (a i) * e i * (∑ k, b k*x i k)) 0 := by
    apply HasDerivAt.sum
    intro i _
    simpa [mul_right_comm] using
      ((((hasDerivAt_id' (0:ℝ)).mul_const (∑ k, b k*x i k)).const_add (a i)).exp.mul_const (e i))
  rw [cancel _ _ _ b ols] at d
  exact d

/-- The control slopes may change with the tilt. The intercept
    direction reads the target derivative through the normal equations. -/
theorem slope (w e z : I → ℝ) (x : I → K → ℝ) (b : K → ℝ) (s : ℝ)
    (ols : ∀ k, ∑ i, w i*e i*x i k = 0)
    (linear : ∑ i, w i * (e i*(∑ k, b k*x i k) - z i) + s = 0) :
    ∑ i, w i*z i = s := by
  simp only [mul_sub,← mul_assoc,sum_sub_distrib,cancel w e x b ols] at linear
  linarith

/-- Correcting for the random treated averaging distribution recovers
    the empirical ATT influence when the normalized control row is w. -/
theorem empirical (T Y f g w τ p : ℝ) :
    (T*(Y-f) - (1-T)*w*(Y-g))/p + T*(f-g-τ)/p =
    (T*(Y-g-τ) - (1-T)*w*(Y-g))/p := by ring

/-- Concentration determines the variance of a weighted mean under
    the common-variance and zero-covariance conditions. -/
theorem effective (w : I → ℝ) (σ : ℝ) (mass : 0 < ∑ i, w i)
    (_v : 0 < ∑ i, (w i)^2) :
    ∑ i, (w i / (∑ j, w j))^2 * σ = σ / ((∑ i, w i)^2 / ∑ i, (w i)^2) := by
  simp only [div_pow,← sum_mul,← sum_div]
  field_simp
  exact mul_comm _ _

/-- Permuting weights preserves ESS but changes the variance when
    independent outcomes have variances one and nine. -/
theorem unequal :
    let f := fun a b : ℝ => (a+b)^2/(a^2+b^2)
    let v := fun a b : ℝ => (a^2+9*b^2)/(a+b)^2
    f 1 3 = f 3 1 ∧ v 1 3 > v 3 1 := by norm_num

/-- Convex stacking preserves common probability bounds. -/
theorem ensemble (w p : I → ℝ) (ε : ℝ) (hw : ∀ i, 0 ≤ w i)
    (one : ∑ i, w i = 1) (hp : ∀ i, p i ∈ Set.Icc ε (1-ε)) :
    ∑ i, w i*p i ∈ Set.Icc ε (1-ε) := by
  constructor
  · simpa [← sum_mul,one] using
      sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hp i).1 (hw i)
  · simpa [← sum_mul,one] using
      sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hp i).2 (hw i)

/-- The boundary of the convex hull can require zero weights.
    A binary indicator absent among treated rows cannot be balanced
    if a control with that indicator must have positive weight. -/
theorem boundary (u x : I → ℝ) (i : I) (hi : x i = 1) (hx : ∀ j, 0 ≤ x j) :
    0 < ∑ j, exp (u j) * x j := by
  refine sum_pos' (fun j _ => mul_nonneg (exp_pos _).le (hx j)) ⟨i,mem_univ _,?_⟩
  rw [hi,mul_one]
  exact exp_pos _

end TopicsLean.TiltScores
