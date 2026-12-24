module
public import TopicsSampling.MLE

@[expose] public section
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace
open scoped Topology

namespace TopicsSampling.Logit
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E × ℝ} {b : E} {J : (E →L[ℝ] E)ˣ}

/-- Correct specification expressed as conditional moment restrictions.
    The response is binary and the residual is orthogonal to functions of X. -/
structure Binary (P : Measure Ω) (Z : Ω → E × ℝ) (b : E) : Prop where
  values : ∀ᵐ ω ∂P, (Z ω).2 = 0 ∨ (Z ω).2 = 1
  mean : ∀ f : E → ℝ, Measurable f →
    Integrable (fun ω => (prob ⟪(Z ω).1,b⟫ - (Z ω).2) * f (Z ω).1) P →
    ∫ ω, (prob ⟪(Z ω).1,b⟫ - (Z ω).2) * f (Z ω).1 ∂P = 0

theorem centered {Z : Ω → E × ℝ} (model : Binary P Z b)
    (h : MemLp (fun ω => grad (Z ω) b) 2 P) :
    ∫ ω, grad (Z ω) b ∂P = 0 := by
  let t := ∫ ω, grad (Z ω) b ∂P
  have hi := h.integrable (by norm_num)
  have eq : ⟪t,t⟫ = 0 := by
    change ⟪t,∫ ω, grad (Z ω) b ∂P⟫ = 0
    rw [← integral_inner hi t]
    simpa only [grad,real_inner_smul_right,mul_comm] using
      model.mean (fun x => ⟪t,x⟫) (by fun_prop) (by
        simpa only [grad,real_inner_smul_right,mul_comm] using hi.const_inner (𝕜 := ℝ) t)
  exact inner_self_eq_zero.mp eq

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gap (z : E × ℝ) (b t : E) (hz : z.2 = 0 ∨ z.2 = 1) :
    ⟪grad z b,t⟫ ^ 2 - ⟪t,secant z b b t⟫ =
      (prob ⟪z.1,b⟫ - z.2) * ((2 * prob ⟪z.1,b⟫ - 1) * ⟪z.1,t⟫ ^ 2) := by
  rw [secantApply,weightSelf,real_inner_smul_right,real_inner_comm z.1 t]
  unfold grad density
  rw [real_inner_smul_left]
  rcases hz with h|h <;> rw [h] <;> ring

/-- Information equality follows from the two Bernoulli values and
    conditional mean. The Hessian and score covariance are population
    quantities here. No equality of the finite sample matrices is used. -/
theorem information (reg : Regular P X b J) (model : Binary P (X 0) b) (t : E) :
    Var[fun ω => ⟪grad (X 0 ω) b,t⟫; P] = ⟪t,J.val t⟫ := by
  have h := reg.moment.inner_const (𝕜 := ℝ) t
  have mean : ∫ ω, ⟪grad (X 0 ω) b,t⟫ ∂P = 0 := by
    simp_rw [real_inner_comm t _]
    rw [integral_inner (reg.moment.integrable (by norm_num)),reg.center,inner_zero_right]
  have ic : Integrable (fun ω => secant (X 0 ω) b b t) P := reg.integrable.apply_continuousLinearMap t
  have hv := ic.const_inner (𝕜 := ℝ) t
  let f := fun x : E => (2 * prob ⟪x,b⟫ - 1) * ⟪x,t⟫ ^ 2
  have mf : Measurable f := by
    have cp : Continuous prob := continuous_iff_continuousAt.mpr
      fun z => (probabilityDerivative z).continuousAt
    unfold f
    fun_prop
  have eq : (fun ω => ⟪grad (X 0 ω) b,t⟫^2 - ⟪t,secant (X 0 ω) b b t⟫) =ᵐ[P]
      (fun ω => (prob ⟪(X 0 ω).1,b⟫ - (X 0 ω).2) * f (X 0 ω).1) :=
    model.values.mono fun ω hw => gap _ _ _ hw
  have h0 := (integral_congr_ae eq).trans (model.mean f mf ((h.integrable_sq.sub hv).congr eq))
  rw [integral_sub h.integrable_sq hv, integral_inner ic,
    ← ContinuousLinearMap.integral_apply reg.integrable, reg.population] at h0
  rw [variance_eq_sub h,mean]
  simpa using sub_eq_zero.mp h0

end TopicsSampling.Logit
