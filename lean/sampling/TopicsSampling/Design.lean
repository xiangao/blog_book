module
public import TopicsSampling.Information

@[expose] public section
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace
open scoped Topology

namespace TopicsSampling.Logit
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E × ℝ} {b : E} {J : (E →L[ℝ] E)ˣ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem designBound (z : E × ℝ) (b : E) : ‖secant z b b‖ ≤ ‖z.1‖^2 := by
  have hd (p : ℝ) : ‖density p‖ ≤ 1 := by
    obtain ⟨hp,hq⟩ := probRange p
    rw [density,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hq.le))]
    exact (mul_le_of_le_one_right hp.le (by linarith)).trans hq.le
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [secantApply,weightSelf,norm_smul,norm_mul]
  calc
    _ ≤ (1 * (‖z.1‖ * ‖v‖)) * ‖z.1‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul (hd _) (norm_inner_le_norm _ _) (norm_nonneg _) zero_le_one) (norm_nonneg _)
    _ = _ := by ring

/-- Sufficient conditions on iid data for coefficient and covariance results. -/
theorem regularOfDesign (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (model : Binary P (X 0) b) (thirdMom : MemLp (fun ω => (X 0 ω).1) 3 P)
    (pop : ∫ ω, secant (X 0 ω) b b ∂P = J.val) : Regular P X b J := by
  have mg : Measurable (fun z : E × ℝ => grad z b) :=
    (gradContinuous.comp (continuous_id.prodMk continuous_const)).measurable
  have mh : Measurable (fun z : E × ℝ => secant z b b) :=
    (secantContinuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).measurable
  have mx : MemLp (fun ω => (X 0 ω).1) 2 P := thirdMom.mono_exponent (by norm_num)
  have m : MemLp (fun ω => grad (X 0 ω) b) 2 P := by
    apply mx.mono ((mg.comp_aemeasurable (idn 0).aemeasurable_fst).aestronglyMeasurable)
    filter_upwards [model.values] with ω h
    change ‖grad (X 0 ω) b‖ ≤ ‖(X 0 ω).1‖
    rw [grad,norm_smul,Real.norm_eq_abs]
    apply mul_le_of_le_one_left (norm_nonneg _)
    obtain ⟨hp,hq⟩ := probRange ⟪(X 0 ω).1,b⟫
    rcases h with h|h <;> rw [h,abs_le] <;> constructor <;> linarith
  refine ⟨ind,idn,m,centered model m,?_,pop,?_⟩
  · apply ((memLp_two_iff_integrable_sq_norm mx.aestronglyMeasurable).mp mx).mono'
      (mh.comp_aemeasurable (idn 0).aemeasurable_fst).aestronglyMeasurable
    exact Eventually.of_forall fun ω => designBound _ _
  · exact MemLp.integrable_norm_pow (p := 3) (by simpa using thirdMom) (by decide)

end TopicsSampling.Logit
