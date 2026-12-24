import TopicsLean.Background

namespace TopicsLean

/-- Chapter 12, equations 2–3. In the nondegenerate mixture, equality
    with the population target depends on the two group means. -/
theorem mixtureEqATE (ρ v₀ v₁ att atu : ℝ)
    (hd : ρ*v₁ + (1-ρ)*v₀ ≠ 0) :
    let w := (1-ρ)*v₀ / (ρ*v₁ + (1-ρ)*v₀)
    w*att + (1-w)*atu = ρ*att + (1-ρ)*atu ↔
      att = atu ∨ (1-ρ)^2*v₀ = ρ^2*v₁ := by
  intro w
  have hw : w = ρ ↔ (1-ρ)^2*v₀ = ρ^2*v₁ := by
    unfold w
    rw [div_eq_iff hd]
    constructor <;> intro h <;> linarith
  rw [← hw, ← sub_eq_zero, show
      w*att + (1-w)*atu - (ρ*att + (1-ρ)*atu) =
      (att-atu)*(w-ρ) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Chapter 12, summary. If assignment balances both potential-outcome
    means, the observed mean contrast equals the population ATE. This
    argument does not divide by the within-arm propensity variance. -/
theorem randomizedContrast {I : Type*} [Fintype I]
    (q D Y Y₀ Y₁ : I → ℝ) (p : ℝ) (ht : 0 < p) (hc : p < 1)
    (binary : ∀ i, D i = 0 ∨ D i = 1)
    (observed : ∀ i, Y i = D i*Y₁ i + (1-D i)*Y₀ i)
    (ex₁ : ∑ i, q i*D i*Y₁ i = p*(∑ i, q i*Y₁ i))
    (ex₀ : ∑ i, q i*D i*Y₀ i = p*(∑ i, q i*Y₀ i)) :
    (∑ i, q i*D i*Y i)/p - (∑ i, q i*(1-D i)*Y i)/(1-p) =
      ∑ i, q i*(Y₁ i-Y₀ i) := by
  have h := EconometricsGuide.Weights.stratumCausalContrast
    q D Y Y₀ Y₁ p ht hc binary observed ex₁ ex₀
  rw [h.1]
  simp only [mul_sub, Finset.sum_sub_distrib, ex₁, ex₀]
  rw [← mul_sub, mul_div_cancel_left₀ _ ht.ne']

/-- Chapter 20, equations 7–9. The rank-one GMM objective is the
    square of the shock-weighted moment. Its zero is unique and equals
    the Rotemberg sum when the individual ratios exist. -/
theorem bartikZero {K : Type*} [Fintype K] (g r f : K → ℝ) (b : ℝ)
    (hf : ∀ k, f k ≠ 0) (relevance : (∑ k, g k*f k) ≠ 0) :
    (∑ k, g k * (r k - b*f k))^2 = 0 ↔
      b = ∑ k, (g k*f k/(∑ j, g j*f j))*(r k/f k) := by
  rw [CausalEconometrics.ShiftShare.rotemberg g r f hf relevance,
      eq_div_iff relevance, sq_eq_zero_iff]
  simp_rw [mul_sub, mul_left_comm (g _) b, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sub_eq_zero, eq_comm]

end TopicsLean
