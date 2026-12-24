module
public import TopicsSampling.Curvature
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
open MeasureTheory RealInnerProductSpace Finset
open scoped Topology

namespace TopicsSampling.Logit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A row consists of a design vector and the response. We use the
    gradient of the negative log likelihood for the root equation. -/
noncomputable def grad (z : E × ℝ) (a : E) := (prob ⟪z.1,a⟫ - z.2) • z.1

noncomputable def secant (z : E × ℝ) (a c : E) : E →L[ℝ] E :=
  weight ⟪z.1,a⟫ ⟪z.1,c⟫ • (innerSL ℝ z.1).smulRight z.1

theorem gradContinuous : Continuous (fun z : (E × ℝ) × E => grad z.1 z.2) := by
  have h : Continuous prob := continuous_iff_continuousAt.mpr
    fun t => (probabilityDerivative t).continuousAt
  unfold grad
  fun_prop

theorem secantContinuous :
    Continuous (fun z : (E × ℝ) × E × E => secant z.1 z.2.1 z.2.2) := by
  have h : Continuous (fun z : (E × ℝ) × E × E =>
      weight ⟪z.1.1,z.2.1⟫ ⟪z.1.1,z.2.2⟫) :=
    weightContinuous.comp (show Continuous (fun z : (E × ℝ) × E × E =>
      (⟪z.1.1,z.2.1⟫,⟪z.1.1,z.2.2⟫)) by fun_prop)
  exact h.smul (((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
    ((innerSL ℝ).continuous.comp (continuous_fst.comp continuous_fst))).clm_apply
      (continuous_fst.comp continuous_fst))

theorem secantApply (z : E × ℝ) (a c v : E) :
    secant z a c v = (weight ⟪z.1,a⟫ ⟪z.1,c⟫ * ⟪z.1,v⟫) • z.1 := by
  rw [mul_smul]
  rfl

theorem expand (z : E × ℝ) (a c : E) :
    secant z a c (c-a) = grad z c - grad z a := by
  rw [secantApply,inner_sub_right,weightEq]
  unfold grad
  rw [← sub_smul,sub_sub_sub_cancel_right]

theorem secantBound (z : E × ℝ) (b a c : E) :
    ‖secant z a c - secant z b b‖ ≤ ‖z.1‖^3 * (‖a-b‖ + ‖c-b‖) := by
  have hw := weightBound ⟪z.1,b⟫ ⟪z.1,a⟫ ⟪z.1,c⟫
  rw [← inner_sub_right,← inner_sub_right] at hw
  have hw' := hw.trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply,secantApply,secantApply,weightSelf,← sub_smul,
    ← sub_mul,norm_smul,norm_mul]
  calc
    _ ≤ (‖z.1‖ * ‖a-b‖ + ‖z.1‖ * ‖c-b‖) * (‖z.1‖ * ‖v‖) * ‖z.1‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hw' (norm_inner_le_norm _ _) (norm_nonneg _)
        (by positivity)) (norm_nonneg _)
    _ = _ := by ring

theorem increasing : StrictMono prob := by
  apply strictMono_of_hasDerivAt_pos probabilityDerivative
  exact fun x => mul_pos (probRange x).1 (sub_pos.mpr (probRange x).2)

theorem nonnegative (z : E × ℝ) (a c : E) :
    0 ≤ ⟪grad z c - grad z a,c-a⟫ := by
  unfold grad
  rw [← sub_smul,sub_sub_sub_cancel_right,real_inner_smul_left,inner_sub_right]
  rcases le_total ⟪z.1,a⟫ ⟪z.1,c⟫ with h|h
  · exact mul_nonneg (sub_nonneg.mpr (increasing.monotone h)) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (increasing.monotone h))
      (sub_nonpos.mpr h)

theorem equalIndex (z : E × ℝ) (a c : E) (h : ⟪grad z c - grad z a,c-a⟫ = 0) :
    ⟪z.1,c-a⟫ = 0 := by
  unfold grad at h
  rw [← sub_smul,sub_sub_sub_cancel_right,real_inner_smul_left] at h
  rcases mul_eq_zero.mp h with hz|hz
  · rw [inner_sub_right, increasing.injective (sub_eq_zero.mp hz), sub_self]
  · exact hz

end TopicsSampling.Logit
