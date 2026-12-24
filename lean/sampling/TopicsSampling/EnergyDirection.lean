module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace TopicsSampling.Energy
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem fullSupport : (stdGaussian E).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure := by
    constructor
    intro s h n e
    exact (h.measure_pos volume n).ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero e)
  unfold stdGaussian
  refine Continuous.isOpenPosMeasure_map (by fun_prop) ?_
  intro x
  let b := stdOrthonormalBasis ℝ E
  exact ⟨(b.repr x).ofLp,b.sum_repr x⟩

def factor := ∫ u, ‖u‖ ∂gaussianReal 0 1

theorem factorPos : 0 < factor := by
  have i : Integrable (fun u => ‖u‖) (gaussianReal 0 1) := (IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm
  have n : 0 ≤ factor := integral_nonneg fun _ => norm_nonneg _
  refine n.lt_of_ne fun e => ?_
  have h := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) i).mp e.symm
  have h' := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h
  have eq : (fun u : ℝ => ‖u‖) = 0 := Measure.eq_of_ae_eq h' (by fun_prop) (by fun_prop)
  simpa using congrFun eq 1

theorem projectLength (x : E) :
    (∫ t, ‖⟪x,t⟫‖ ∂stdGaussian E) = factor*‖x‖ := by
  let L := innerSL ℝ x
  have h : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable,Measure.map_id⟩
  have e : (stdGaussian E).map L =
      (gaussianReal 0 1).map (fun u => ‖x‖*id u) := by
    rw [IsGaussian.map_eq_gaussianReal L,variance_dual_stdGaussian,
      integral_strongDual_stdGaussian,(gaussianReal_const_mul h ‖x‖).map_eq]
    simp [L,innerSL_apply_norm,Real.toNNReal_of_nonneg (sq_nonneg _)]
  have g := congrArg (fun μ : Measure ℝ => ∫ u, ‖u‖ ∂μ) e
  change (∫ u, ‖u‖ ∂(stdGaussian E).map L) = ∫ u, ‖u‖ ∂(gaussianReal 0 1).map
    (fun v => ‖x‖*id v) at g
  rw [integral_map L.continuous.aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at g
  simp only [id_eq,norm_mul,norm_norm,integral_const_mul,L,innerSL_apply_apply] at g
  exact g.trans (mul_comm _ _)

variable {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def image (P : Measure E) (t : E) := P.map fun x => ⟪x,t⟫

theorem identify (h : ∀ᵐ t ∂stdGaussian E, image P t = image Q t) : P = Q := by
  have : (stdGaussian E).IsOpenPosMeasure := fullSupport
  have e (M : Measure E) (t : E) : charFun M t = charFun (image M t) 1 := by
    simpa [image] using charFun_map_eq_charFun_map_inner_one
      (μ := M) (Y := id) measurable_id.aemeasurable t
  refine Measure.ext_of_charFun (Measure.eq_of_ae_eq (μ := stdGaussian E) ?_
    continuous_charFun continuous_charFun)
  filter_upwards [h] with t ht
  rw [e P,e Q,ht]

end
end TopicsSampling.Energy
