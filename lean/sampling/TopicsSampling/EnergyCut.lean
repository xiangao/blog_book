module
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real
namespace TopicsSampling.Energy
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [SecondCountableTopology E] {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def gap (P Q : Measure E) := ∫ z, ‖z.1-z.2‖ ∂P.prod Q
def risk (P Q : Measure E) := gap P Q - gap Q Q/2

theorem first (p : Integrable id P) (q : Integrable id Q) :
    Integrable (fun z => ‖z.1-z.2‖) (P.prod Q) := ((p.comp_fst Q).sub (q.comp_snd P)).norm

/-- Exchange averaging and a nonnegative decomposition of distance. -/
theorem split {T : Type*} [MeasurableSpace T] {μ : Measure T} [SFinite μ]
    (p : Integrable id P) (q : Integrable id Q)
    {f : (E × E) → T → ℝ} (m : Measurable (Function.uncurry f))
    (n : ∀ z t, 0 ≤ f z t) (i : ∀ z, Integrable (f z) μ) (c : ℝ)
    (h : ∀ z, (∫ t, f z t ∂μ) = c*‖z.1-z.2‖) :
    Integrable (fun t => ∫ z, f z t ∂P.prod Q) μ ∧
      (∫ t, ∫ z, f z t ∂P.prod Q ∂μ) = c*gap P Q := by
  have a : Integrable (Function.uncurry f) ((P.prod Q).prod μ) := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨ae_of_all _ i,?_⟩
    simp only [Function.uncurry_def,norm_eq_abs,abs_of_nonneg (n _ _),h]
    exact (first p q).const_mul _
  refine ⟨a.integral_prod_right,?_⟩
  rw [← integral_integral_swap a]
  simp_rw [h]
  rw [integral_const_mul]
  rfl

def cut (z : ℝ × ℝ) (t : ℝ) :=
  (Ico z.1 z.2).indicator (1 : ℝ → ℝ) t + (Ico z.2 z.1).indicator (1 : ℝ → ℝ) t

theorem length (z : ℝ × ℝ) : (∫ t, cut z t) = 1*‖z.1-z.2‖ := by
  have i (a b : ℝ) : Integrable ((Ico a b).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  unfold cut
  rw [integral_add (i _ _) (i _ _),integral_indicator_one measurableSet_Ico,
    integral_indicator_one measurableSet_Ico,volume_real_Ico,volume_real_Ico,norm_eq_abs]
  cases le_total z.1 z.2 with
  | inl h => rw [max_eq_left (by linarith),max_eq_right (by linarith),abs_of_nonpos (by linarith)]; ring
  | inr h => rw [max_eq_right (by linarith),max_eq_left (by linarith),abs_of_nonneg (by linarith)]; ring

theorem measurableCut : Measurable (Function.uncurry cut) := by
  simp only [cut,Function.uncurry_def,Set.indicator,Set.mem_Ico]
  have a := measurable_fst.comp (measurable_fst : Measurable (Prod.fst : (ℝ × ℝ) × ℝ → _))
  have b := measurable_snd.comp (measurable_fst : Measurable (Prod.fst : (ℝ × ℝ) × ℝ → _))
  have t : Measurable (Prod.snd : (ℝ × ℝ) × ℝ → _) := measurable_snd
  exact (Measurable.ite ((measurableSet_le a t).inter (measurableSet_lt t b))
      measurable_const measurable_const).add
    (Measurable.ite ((measurableSet_le b t).inter (measurableSet_lt t a))
      measurable_const measurable_const)

end
end TopicsSampling.Energy
