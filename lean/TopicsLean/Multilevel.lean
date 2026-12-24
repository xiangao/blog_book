import Mathlib

namespace TopicsLean.Multilevel
open Real
open scoped RealInnerProductSpace

/-- Chapter 37. Take H to be the real space of centered square-integrable
    random variables with inner product E[XY]. Only orthogonality across
    different levels is needed. The two rows share the same region. -/
theorem components {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d e f : H) (t u : ℝ)
    (ad : ⟪a,d⟫ = 0) (bd : ⟪b,d⟫ = 0) (af : ⟪a,f⟫ = 0) (bf : ⟪b,f⟫ = 0)
    (ca : ⟪c,a⟫ = 0) (cb : ⟪c,b⟫ = 0) (cf : ⟪c,f⟫ = 0)
    (ea : ⟪e,a⟫ = 0) (eb : ⟪e,b⟫ = 0) (ed : ⟪e,d⟫ = 0) :
    ⟪a + t • b + c + e, a + u • b + d + f⟫ =
    ⟪a,a⟫ + (t+u)*⟪a,b⟫ + t*u*⟪b,b⟫ + ⟪c,d⟫ + ⟪e,f⟫ := by
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    ad,bd,af,bf,ca,cb,cf,ea,eb,ed,real_inner_comm a b]
  ring

/-- Diagonal and off-diagonal entries of the random-effects covariance.
    c,d denote state effects and e,f row errors. -/
def region (v k w t u : ℝ) : ℝ := v + (t+u)*k + t*u*w

noncomputable def corr (x y z : ℝ) := z / (√x * √y)

theorem interceptICC (v s r : ℝ) (pos : 0 < v+s+r) :
    let V := region v 0 0 0 0+s+r
    corr V V (v+s) = (v+s)/(v+s+r) ∧
    corr V V v = v/(v+s+r) ∧ corr V V 0 = 0 := by
  dsimp [corr,region]
  simp only [mul_zero,add_zero]
  rw [← sq, sq_sqrt pos.le,zero_div]
  exact ⟨rfl,rfl,rfl⟩

/-- Two distinct rows in a state have a common state intercept. A
    time difference removes both random intercepts and their covariance
    with the slope. Residuals at distinct dates are uncorrelated. -/
theorem difference (v k w t u s r q : ℝ) :
    region v k w t t+s+r + (region v k w u u+s+q) -
      2*(region v k w t u+s) = (t-u)^2*w + r + q := by unfold region; ring

/-- Translate the origin forward by h. The new intercept is a+h b. -/
theorem recenter (v k w t u h : ℝ) :
    region (v+2*h*k+h^2*w) (k+h*w) w (t-h) (u-h) = region v k w t u := by
  unfold region; ring

theorem independenceChanges (h w : ℝ) (hh : h ≠ 0) (hw : 0 < w) :
    (0:ℝ)+h*w ≠ 0 := by simpa using mul_ne_zero hh hw.ne'

/-- varExp is exponential in standard deviation. Moving the origin
    changes the baseline scale, leaving each row variance invariant. -/
theorem recenterError (σ γ t h : ℝ) :
    (σ*exp (γ*h))^2 * exp (2*γ*(t-h)) = σ^2 * exp (2*γ*t) := by
  rw [mul_pow,← exp_nat_mul, mul_assoc,← exp_add]
  congr 2
  ring

theorem errorRatio (σ γ t u : ℝ) (h : σ ≠ 0) :
    (σ*exp (γ*t))^2 / (σ*exp (γ*u))^2 = exp (2*γ*(t-u)) := by
  rw [mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul,
    mul_div_mul_left _ _ (pow_ne_zero 2 h),← exp_sub]
  congr 2
  ring

end TopicsLean.Multilevel
