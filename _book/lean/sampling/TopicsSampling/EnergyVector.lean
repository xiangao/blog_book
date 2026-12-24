module
public import TopicsSampling.EnergyDirection
public import TopicsSampling.EnergyScore

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace TopicsSampling.Energy
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

instance projected (P : Measure E) [IsProbabilityMeasure P] (t : E) :
    IsProbabilityMeasure (image P t) := by
  constructor
  unfold image
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

omit [IsProbabilityMeasure P] [FiniteDimensional ℝ E] in
theorem finite (p : Integrable id P) (t : E) : Integrable id (image P t) := by
  unfold image
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact p.inner_const t

omit [IsProbabilityMeasure P] in
theorem projectedGap (t : E) :
    gap (image P t) (image Q t) = ∫ z, ‖⟪z.1-z.2,t⟫‖ ∂P.prod Q := by
  have m : Measurable (fun x : E => ⟪x,t⟫) := by fun_prop
  unfold gap image
  rw [Measure.map_prod_map _ _ m m,integral_map (m.prodMap m).aemeasurable (by fun_prop)]
  simp [inner_sub_left]

theorem averageGap (p : Integrable id P) (q : Integrable id Q) :
    Integrable (fun t => gap (image P t) (image Q t)) (stdGaussian E) ∧
    (∫ t, gap (image P t) (image Q t) ∂stdGaussian E) = factor*gap P Q := by
  simp_rw [projectedGap]
  refine split p q (f := fun z t => ‖⟪z.1-z.2,t⟫‖) ?_ (fun _ _ => norm_nonneg _)
    (fun z => ?_) factor (fun z => projectLength (z.1-z.2))
  · unfold Function.uncurry
    fun_prop
  · have i : Integrable id (stdGaussian E) := IsGaussian.integrable_id
    exact (i.const_inner (𝕜 := ℝ) _).norm

theorem averaged (p : Integrable id P) (q : Integrable id Q) :
    Integrable (fun t => risk (image P t) (image Q t)) (stdGaussian E) ∧
    (∫ t, risk (image P t) (image Q t) ∂stdGaussian E) = factor*risk P Q := by
  obtain ⟨a,h⟩ := averageGap p q
  obtain ⟨b,g⟩ := averageGap q q
  refine ⟨a.sub (b.div_const _),?_⟩
  unfold risk
  rw [integral_sub a (b.div_const _),integral_div,h,g]
  ring

/-- The ordinary Euclidean energy score is strictly proper under
    first moments, even when the response law has atoms. -/
theorem optimal (p : Integrable id P) (q : Integrable id Q) :
    risk P P ≤ risk P Q ∧ (risk P Q = risk P P ↔ P = Q) := by
  obtain ⟨a,h⟩ := averaged p q
  obtain ⟨b,g⟩ := averaged p p
  let f := fun t => risk (image P t) (image Q t) - risk (image P t) (image P t)
  have n : 0 ≤ f := fun t => proper (finite p t) (finite q t) |> sub_nonneg.mpr
  have s : (∫ t, f t ∂stdGaussian E) = factor*(risk P Q-risk P P) := by
    unfold f
    rw [integral_sub a b,h,g,mul_sub]
  constructor
  · have z := integral_nonneg (μ := stdGaussian E) n
    rw [s] at z
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right z factorPos)
  refine ⟨fun e => ?_,by rintro rfl; rfl⟩
  rw [e,sub_self,mul_zero,integral_eq_zero_iff_of_nonneg n (a.sub b)] at s
  apply identify
  filter_upwards [s] with t ht
  exact (strict (finite p t) (finite q t)).mp (sub_eq_zero.mp ht)

end
end TopicsSampling.Energy
