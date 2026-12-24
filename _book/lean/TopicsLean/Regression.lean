import TopicsLean.Weights

namespace TopicsLean.Regression

/-- Chapter 12. A population fit with intercept, binary treatment and
    additive controls. Only two normal equations and mean balance of
    the fitted controls are needed. We do not divide by Var(p(X)). -/
theorem balancedSlope {I : Type*} [Fintype I] (q D Y c : I → ℝ) (p b : ℝ)
    (ht : 0 < p) (hc : p < 1)
    (share : ∑ i, q i*D i = p)
    (binary : ∀ i, D i = 0 ∨ D i = 1)
    (balance : ∑ i, q i*D i*c i = p*(∑ i, q i*c i))
    (intercept : ∑ i, q i*(Y i - c i - b*D i) = 0)
    (treatment : ∑ i, q i*D i*(Y i - c i - b*D i) = 0) :
    b = (∑ i, q i*D i*Y i)/p - (∑ i, q i*(1-D i)*Y i)/(1-p) := by
  have pair (i : I) : q i*D i*(b*D i) = b*(q i*D i) := by
    rcases binary i with h|h <;> simp [h,mul_comm]
  have total (i : I) : q i*(b*D i) = b*(q i*D i) := by ring
  simp only [mul_sub, pair, total, Finset.sum_sub_distrib, ← Finset.mul_sum,
    balance, share] at intercept treatment
  have tr : ∑ i, q i*D i*Y i = p*((∑ i, q i*c i)+b) := by linarith
  have co : ∑ i, q i*(1-D i)*Y i = (1-p)*(∑ i, q i*c i) := by
    simp only [mul_sub, mul_one, sub_mul, Finset.sum_sub_distrib]
    linarith
  rw [tr, co, mul_div_cancel_left₀ _ ht.ne', mul_div_cancel_left₀ _ (sub_pos.mpr hc).ne']
  ring

/-- A randomized design balances the conditional potential means and
    every fitted function of baseline controls. The conclusion is a
    population identity, not an exact equality in every random sample. -/
theorem randomizedSlope {I : Type*} [Fintype I] (q D Y Y₀ Y₁ c : I → ℝ) (p b : ℝ)
    (ht : 0 < p) (hc : p < 1)
    (share : ∑ i, q i*D i = p) (binary : ∀ i, D i = 0 ∨ D i = 1)
    (observed : ∀ i, Y i = D i*Y₁ i + (1-D i)*Y₀ i)
    (ex₁ : ∑ i, q i*D i*Y₁ i = p*(∑ i, q i*Y₁ i))
    (ex₀ : ∑ i, q i*D i*Y₀ i = p*(∑ i, q i*Y₀ i))
    (balance : ∑ i, q i*D i*c i = p*(∑ i, q i*c i))
    (intercept : ∑ i, q i*(Y i - c i - b*D i) = 0)
    (treatment : ∑ i, q i*D i*(Y i - c i - b*D i) = 0) :
    b = ∑ i, q i*(Y₁ i-Y₀ i) :=
  (balancedSlope q D Y c p b ht hc share binary balance intercept treatment).trans
    (randomizedContrast q D Y Y₀ Y₁ p ht hc binary observed ex₁ ex₀)

/-- Chapter 4, equations 5–8. Given the two projections' orthogonality
    conditions, the residual weights represent the coefficient. Their
    sum is zero and their treatment and control totals are one and minus one. -/
theorem residualWeights {I : Type*} [Fintype I] (D Y fitted c r : I → ℝ) (b : ℝ)
    (residual : ∀ i, r i = D i - fitted i)
    (center : ∑ i, r i = 0)
    (proj : ∑ i, r i*fitted i = 0)
    (control : ∑ i, r i*c i = 0)
    (scoreD : ∑ i, D i*(Y i - b*D i - c i) = 0)
    (scoreFit : ∑ i, fitted i*(Y i - b*D i - c i) = 0)
    (rank : ∑ i, (r i)^2 ≠ 0) :
    let w := fun i => r i / ∑ j, (r j)^2
    (∑ i, w i*Y i) = b ∧ (∑ i, w i) = 0 ∧
      (∑ i, w i*D i) = 1 ∧ (∑ i, w i*(1-D i)) = -1 := by
  intro w
  have hd : (∑ i, r i*D i) = ∑ i, (r i)^2 := by
    have h (i) : r i*D i = (r i)^2 + r i*fitted i := by rw [residual]; ring
    simp only [h, Finset.sum_add_distrib, proj, add_zero]
  have hs : ∑ i, r i*(Y i - b*D i - c i) = 0 := by
    simp only [residual, sub_mul, Finset.sum_sub_distrib, scoreD, scoreFit, sub_self]
  have hprod (i) : r i*(b*D i) = b*(r i*D i) := by ring
  simp only [mul_sub,hprod,Finset.sum_sub_distrib,← Finset.mul_sum,control,hd,sub_zero] at hs
  have hw : (∑ i, w i) = 0 := by simp only [w, ← Finset.sum_div, center, zero_div]
  have h1 : (∑ i, w i*D i) = 1 := by
    simp only [w, div_mul_eq_mul_div, ← Finset.sum_div, hd, div_self rank]
  refine ⟨?_, hw, h1, ?_⟩
  · simp only [w, div_mul_eq_mul_div, ← Finset.sum_div]
    exact (div_eq_iff rank).mpr (sub_eq_zero.mp hs)
  · simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw, h1, zero_sub]


/-- Chapter 4, lines 140–153. Even with constant individual effects,
    balanced signed weights retain a weighted sum of outcome shocks. -/
theorem constantEffectNoise {I : Type*} [Fintype I]
    (w D X Y u : I → ℝ) (a τ γ : ℝ)
    (model : ∀ i, Y i = a + τ*D i + γ*X i + u i)
    (total : ∑ i, w i = 0) (treated : ∑ i, w i*D i = 1)
    (balance : ∑ i, w i*X i = 0) :
    (∑ i, w i*Y i) - τ = ∑ i, w i*u i := by
  have term (i) : w i * Y i = a*w i + τ*(w i*D i) + γ*(w i*X i) + w i*u i := by
    rw [model]
    ring
  simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum, total, treated, balance]
  ring

end TopicsLean.Regression
