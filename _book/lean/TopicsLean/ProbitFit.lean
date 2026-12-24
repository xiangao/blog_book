import TopicsLean.Probit
import TopicsLean.MundlakProjection

open Real ProbabilityTheory MeasureTheory Finset
namespace TopicsLean.ProbitFit
open Probit
noncomputable def φ := gaussianPDFReal 0 1

theorem density (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp.const_mul
    (√(2*π))⁻¹
  convert h using 1
  · ext
    simp [φ,gaussianPDFReal]
  · simp [φ,gaussianPDFReal]
    ring

theorem positive (x : ℝ) : 0 < φ x := gaussianPDFReal_pos _ _ _ one_ne_zero

theorem increasing : StrictMono Φ := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(cdfDerivative x).deriv]
  exact positive _

theorem interior (x : ℝ) : 0 < Φ x ∧ Φ x < 1 := by
  have lo : 0 ≤ Φ (x-1) := integral_nonneg (gaussianPDFReal_nonneg _ _)
  have hi : Φ (x+1) ≤ 1 := by
    rw [← integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero]
    exact setIntegral_le_integral (integrable_gaussianPDFReal _ _)
      (ae_of_all _ (gaussianPDFReal_nonneg _ _))
  exact ⟨lo.trans_lt (increasing (by linarith)),(increasing (by linarith : x < x+1)).trans_le hi⟩

noncomputable def loss (y z : ℝ) := -(y*log (Φ z) + (1-y)*log (1-Φ z))
noncomputable def ratio (z : ℝ) := φ z/(Φ z*(1-Φ z))
noncomputable def score (y z : ℝ) := (Φ z-y)*ratio z

theorem weight (z : ℝ) : 0 < ratio z :=
  div_pos (positive z) (mul_pos (interior z).1 (sub_pos.mpr (interior z).2))

theorem derivative (y z : ℝ) : HasDerivAt (loss y) (score y z) z := by
  have l := (interior z).1.ne'
  have r := (sub_pos.mpr (interior z).2).ne'
  have h : HasDerivAt Φ (φ z) z := cdfDerivative _
  convert (((h.log l).const_mul y).add (((h.const_sub 1).log r).const_mul (1-y))).neg using 1
  unfold score ratio
  field_simp
  ring

/-- The expected Bernoulli loss given the history is uniquely minimized
    at the true index, regardless of the joint distribution across dates. -/
theorem population (z w : ℝ) (hne : z ≠ w) : loss (Φ z) z < loss (Φ z) w := by
  have c : Continuous (loss (Φ z)) :=
    continuous_iff_continuousAt.mpr fun x => (derivative _ x).continuousAt
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨x,⟨l,_⟩,e⟩ := exists_hasDerivAt_eq_slope _ _ h c.continuousOn
      (fun x _ => derivative (Φ z) x)
    have t := (eq_div_iff (sub_pos.mpr h).ne').mp e
    have s : 0 < score (Φ z) x := mul_pos (sub_pos.mpr (increasing l)) (weight _)
    linarith [mul_pos s (sub_pos.mpr h)]
  · obtain ⟨x,⟨_,r⟩,e⟩ := exists_hasDerivAt_eq_slope _ _ h c.continuousOn
      (fun x _ => derivative (Φ z) x)
    have t := (eq_div_iff (sub_pos.mpr h).ne').mp e
    have s : score (Φ z) x < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr (increasing r)) (weight _)
    linarith [mul_neg_of_neg_of_pos s (sub_pos.mpr h)]

theorem information (z : ℝ) :
    Φ z * score 1 z + (1-Φ z) * score 0 z = 0 ∧
    Φ z * (score 1 z)^2 + (1-Φ z) * (score 0 z)^2 = φ z * ratio z ∧
    HasDerivAt (score (Φ z)) (φ z * ratio z) z := by
  have l := (interior z).1.ne'
  have r := (sub_pos.mpr (interior z).2).ne'
  refine ⟨by unfold score; ring,?_,?_⟩
  · unfold score ratio
    field_simp
    ring
  · have h : HasDerivAt Φ (φ z) z := cdfDerivative _
    have q := (density z).div (h.mul (h.const_sub 1)) (mul_ne_zero l r)
    simpa only [score,ratio,sub_self,zero_mul,add_zero] using (h.sub_const (Φ z)).mul q

/-- A measurable directional regressor can depend on the entire history. -/
theorem unbiased {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : MeasurableSpace Ω} (le : H ≤ M)
    (y z x : Ω → ℝ) (hz : StronglyMeasurable[H] z) (hx : StronglyMeasurable[H] x)
    (iy : Integrable y P) (ip : Integrable (Φ ∘ z) P)
    (prod : Integrable (fun ω => x ω * score (y ω) (z ω)) P)
    (model : P[y|H] =ᵐ[P] Φ ∘ z) :
    (∫ ω, x ω * score (y ω) (z ω) ∂P) = 0 := by
  have hc : Continuous Φ := continuous_iff_continuousAt.mpr fun t => (cdfDerivative t).continuousAt
  have hp : Continuous φ := continuous_iff_continuousAt.mpr fun t => (density t).continuousAt
  have h := hc.comp_stronglyMeasurable hz
  have a : StronglyMeasurable[H] (fun ω => -(x ω * ratio (z ω))) :=
    (hx.measurable.mul ((hp.measurable.comp hz.measurable).div
      (h.measurable.mul (measurable_const.sub h.measurable)))).neg.stronglyMeasurable
  have e : (fun ω => x ω * score (y ω) (z ω)) =
      (fun ω => -(x ω * ratio (z ω))) * (y - Φ ∘ z) := by
    funext ω
    simp [score]
    ring
  rw [e] at prod
  change (∫ ω, (fun t => x t * score (y t) (z t)) ω ∂P) = 0
  rw [e]
  exact MundlakProjection.test (M := M) (P := P) le y (Φ ∘ z) _ h a iy ip prod model

end TopicsLean.ProbitFit
