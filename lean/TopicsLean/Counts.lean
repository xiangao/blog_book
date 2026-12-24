import TopicsLean.Probit

namespace TopicsLean.Counts
open Real MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Chapter 23. Work under the law in a fixed covariate stratum.
    B=1 retains the count, including any sampling zeros. -/
theorem independentGate (B C : Ω → ℝ) (ind : IndepFun B C μ)
    (hB : Integrable B μ) (hC : Integrable C μ) (a b x p : ℝ)
    (gate : ∫ i, B i ∂μ = p) (pos : 0 < p)
    (mean : ∫ i, C i ∂μ = exp (a+b*x)) :
    log (∫ i, B i*C i ∂μ) = (a+log p)+b*x := by
  change log (∫ i, (B*C) i ∂μ) = _
  rw [ind.integral_mul_of_integrable hB hC,gate,mean,log_mul pos.ne' (exp_pos _).ne',log_exp]
  ring

theorem gatedVariance (B C : Ω → ℝ) (binary : ∀ i, B i = 0 ∨ B i = 1)
    (ind : IndepFun B C μ) (hB : Integrable B μ)
    (hC : Integrable C μ) (h2 : Integrable (fun i => C i^2) μ)
    (p m : ℝ) (gate : ∫ i, B i ∂μ = p)
    (mean : ∫ i, C i ∂μ = m) (poisson : ∫ i, C i^2 ∂μ = m+m^2) :
    (∫ i, (B i*C i)^2 ∂μ) - (∫ i, B i*C i ∂μ)^2 =
      p*m+p*(1-p)*m^2 := by
  have h (i : Ω) : (B i*C i)^2 = B i*(C i)^2 := by
    rcases binary i with h|h <;> simp [h]
  have sqind : IndepFun B (fun i => C i^2) μ :=
    ind.comp measurable_id (measurable_id.pow_const 2)
  have e1 := ind.integral_mul_of_integrable hB hC
  have e2 := sqind.integral_mul_of_integrable hB h2
  change (∫ i, B i * C i ∂μ) = _ at e1
  change (∫ i, B i * C i^2 ∂μ) = _ at e2
  simp only [gate,mean,poisson] at e1 e2
  simp only [h,e1,e2]
  ring

/-- The positive part of the hurdle fit conditions away both
    kinds of zero. m here is the untruncated count mean. -/
theorem positiveMean (p m : ℝ) (hp : 0 < p) (hm : 0 < m) :
    let positive := p*(1-exp (-m))
    (1-positive = (1-p)+p*exp (-m)) ∧
    p*m/positive = m/(1-exp (-m)) ∧ m < m/(1-exp (-m)) := by
  have h : 0 < 1-exp (-m) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hm))
  intro positive
  refine ⟨by unfold positive; ring, ?_, ?_⟩
  · unfold positive
    field_simp
    ring
  · rw [lt_div_iff₀ h]
    nlinarith [mul_pos hm (exp_pos (-m))]

/-- A normalized Bernoulli gate can alter a fitted two-point
    contrast. The shift depends on the log ratio of retention rates. -/
theorem dependentGate (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q) :
    log (q*exp (a+b))-log (p*exp a) = b+log (q/p) := by
  rw [log_mul hq.ne' (exp_pos _).ne',log_mul hp.ne' (exp_pos _).ne',
      log_exp,log_exp,log_div hq.ne' hp.ne']
  ring

/-- The Poisson population objective has a unique maximizer in the
    log mean, independently of the remaining count distribution. -/
theorem poissonTarget (η u : ℝ) (h : u ≠ η) :
    exp η*u-exp u < exp η*η-exp η := by
  have hp := mul_lt_mul_of_pos_right (add_one_lt_exp (sub_ne_zero.mpr h)) (exp_pos η)
  rw [← exp_add,sub_add_cancel] at hp
  linarith

theorem floorBounds [IsProbabilityMeasure μ] (η : Ω → ℝ) (m : ℝ) (v : NNReal)
    (normal : μ.map η = gaussianReal m v)
    (hi : Integrable (fun i => exp (η i)) μ)
    (hf : Integrable (fun i => (⌊exp (η i)⌋ : ℝ)) μ) :
    let a := ∫ i, (⌊exp (η i)⌋ : ℝ) ∂μ
    exp (m+v/2)-1 ≤ a ∧ a ≤ exp (m+v/2) := by
  intro a
  rw [← TopicsLean.Probit.normalBaseline η m v normal]
  refine ⟨?_, integral_mono hf hi fun i => Int.floor_le _⟩
  have le := integral_mono (hi.sub (integrable_const (1:ℝ))) hf
    (fun i => by simpa only [Pi.sub_apply] using (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one (exp (η i)))).le)
  simpa [integral_sub hi (integrable_const (1:ℝ)),a] using le

/-- Normal design. After profiling the intercept the population
    slope equation reduces to the ratio of the two count moments.
    The last two hypotheses are the tilted normal moments. -/
theorem normalTarget (m n a b : ℝ) (hm : 0 < m)
    (intercept : m = exp (a+b^2/2)) (slope : n = b*exp (a+b^2/2)) :
    b = n/m := by
  rw [eq_div_iff hm.ne',intercept,slope]

/-- The integer expansion used to enclose the floored lognormal
    moments numerically. The replacement only affects the tail. -/
theorem capError (x : ℝ) (K : ℕ) (ht : (K:ℝ) ≤ exp x) :
    0 ≤ exp x - (⌊exp x⌋ : ℝ) ∧ exp x - (⌊exp x⌋ : ℝ) < 1 ∧
    (K:ℝ) ≤ (⌊exp x⌋ : ℝ) := by
  have h : (K:ℤ) ≤ ⌊exp x⌋ := Int.le_floor.mpr (by simpa using ht)
  exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (by
    simpa [add_comm] using Int.lt_floor_add_one (exp x)),by exact_mod_cast h⟩

/-- The two normal moments used in the slope equation, including
    the legitimacy of differentiating the moment generating function. -/
theorem gaussianTilt (x : Ω → ℝ) (law : μ.map x = gaussianReal 0 1) (b : ℝ) :
    (∫ i, exp (b*x i) ∂μ) = exp (b^2/2) ∧
    (∫ i, x i*exp (b*x i) ∂μ) = b*exp (b^2/2) := by
  have val (t : ℝ) : mgf x μ t = exp (t^2/2) := by
    simpa using mgf_gaussianReal law t
  have all : integrableExpSet x μ = Set.univ := by
    ext t
    simp only [Set.mem_univ,iff_true]
    change Integrable (fun i => exp (t*x i)) μ
    by_contra bad
    have hx := val t
    unfold mgf at hx
    rw [integral_undef bad] at hx
    exact (exp_pos _).ne hx
  refine ⟨val b,?_⟩
  have hd := hasDerivAt_mgf (show b ∈ interior (integrableExpSet x μ) by simp [all])
  have h : HasDerivAt (mgf x μ) (b*exp (b^2/2)) b := by
    rw [funext val]
    convert (((hasDerivAt_id' b).pow 2).div_const 2).exp using 1
    ring
  exact hd.unique h

end TopicsLean.Counts
