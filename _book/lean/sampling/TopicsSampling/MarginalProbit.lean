module
public import TopicsSampling.ScoreBase

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real

namespace TopicsSampling.MarginalProbit

noncomputable def Φ (x : ℝ) := (gaussianReal 0 1).real (Iic x)

theorem density (x : ℝ) : Φ x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
  rw [Φ,Measure.real_def,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal]
  exact integral_nonneg (fun t => gaussianPDFReal_nonneg _ _ _)

/-- Conditional on a history, the Gaussian remainder is independent
    of the standard normal threshold shock. No independence across
    dates enters this calculation. Zero intercept variance is allowed. -/
theorem integrated (v : NNReal) (x : ℝ) :
    (∫ a, Φ (x+a) ∂gaussianReal 0 v) = Φ (x / √(1+(v:ℝ))) := by
  let P := (gaussianReal 0 1).prod (gaussianReal 0 v)
  have h1 : HasLaw (fun w : ℝ × ℝ => w.1) (gaussianReal 0 1) P :=
    ⟨by fun_prop,by simp [P,Measure.map_fst_prod]⟩
  have h2 : HasLaw (fun w : ℝ × ℝ => w.2) (gaussianReal 0 v) P :=
    ⟨by fun_prop,by simp [P,Measure.map_snd_prod]⟩
  have ind : IndepFun (fun w : ℝ × ℝ => w.1) (fun w => 0-w.2) P :=
    indepFun_prod (X := id) (Y := fun a : ℝ => 0-a) measurable_id (by fun_prop)
  have diff : HasLaw (fun w : ℝ × ℝ => w.1-w.2) (gaussianReal 0 (1+v)) P := by
    refine ⟨by fun_prop,?_⟩
    have h := gaussianReal_add_gaussianReal_of_indepFun ind h1 (gaussianReal_const_sub h2 0)
    simpa [Pi.add_def,sub_eq_add_neg] using h
  let d := √(1+(v:ℝ))
  have pos : 0 < d := by unfold d; positivity
  have e : NNReal.mk (d^2) (sq_nonneg _) = 1+v := by
    ext
    simp [d,Real.sq_sqrt (by positivity : 0 ≤ 1+(v:ℝ))]
  have law := gaussianReal_div_const diff d
  rw [zero_div,e,div_self (by positivity : (1:NNReal)+v ≠ 0)] at law
  let S := {w : ℝ × ℝ | w.1 ≤ x+w.2}
  have m : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  have ev : (fun w : ℝ × ℝ => (w.1-w.2)/d) ⁻¹' Iic (x/d) = S := by
    ext w
    simp [S,div_le_div_iff_of_pos_right pos]
  change _ = (gaussianReal 0 1).real (Iic (x/d))
  rw [Measure.real_def,← law.map_eq, Measure.map_apply_of_aemeasurable law.aemeasurable
    measurableSet_Iic,ev]
  have f : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) P := (integrable_const 1).indicator m
  have sum := integral_prod_symm _ f
  rw [integral_indicator_one m] at sum
  refine Eq.trans ?_ sum.symm
  apply integral_congr_ae
  filter_upwards with a
  have eq : (fun z => S.indicator (1 : ℝ × ℝ → ℝ) (z,a)) =
      (Iic (x+a)).indicator (1 : ℝ → ℝ) := by
    funext z
    simp [S,Set.indicator]
  rw [show (∫ z, S.indicator (1 : ℝ × ℝ → ℝ) (z,a) ∂gaussianReal 0 1) =
      ∫ z, (Iic (x+a)).indicator (1 : ℝ → ℝ) z ∂gaussianReal 0 1 from
        integral_congr_ae (Filter.EventuallyEq.of_eq eq),integral_indicator_one measurableSet_Iic]
  rfl

end TopicsSampling.MarginalProbit
