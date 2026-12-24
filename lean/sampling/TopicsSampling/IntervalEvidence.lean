module
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real
namespace TopicsSampling.Equivalence
noncomputable section

/-- Conditional density of X/h where X is a unit-variance normal
    with mean a. The factor h is essential in the mixture. -/
def kernel (a h t : ℝ) := h * gaussianPDFReal 0 1 (h*t-a)

theorem scale (a h : ℝ) (hh : 0 < h) (S : Set ℝ) (m : MeasurableSet S) :
    (gaussianReal a 1).real {x | x/h ∈ S} = ∫ t in S, kernel a h t := by
  have m' : MeasurableSet {x : ℝ | x/h ∈ S} := m.preimage (measurable_id.div_const h)
  rw [← integral_indicator_one m',
    integral_gaussianReal_eq_integral_smul one_ne_zero,← integral_indicator m]
  let f (x : ℝ) := gaussianPDFReal a 1 x * (S.indicator 1 (x/h))
  change (∫ x, f x) = _
  calc
    _ = h * ∫ t, f (h*t) := by
      rw [Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr hh),
        ← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      simp only [f,mul_div_cancel_left₀ _ hh.ne']
      by_cases ht : t ∈ S <;> simp [ht,kernel,gaussianPDFReal_sub]

theorem normalized (a h : ℝ) (hh : 0 < h) : (∫ t, kernel a h t) = 1 := by
  simpa using (scale a h hh univ MeasurableSet.univ).symm

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem density (H : Ω → ℝ) (m : Measurable H) (p : ∀ᵐ w ∂P, 0 < H w)
    (a : ℝ) (S : Set ℝ) (ms : MeasurableSet S) :
    (P.prod (gaussianReal a 1)).real {z | z.2 / H z.1 ∈ S} =
      ∫ t in S, ∫ w, kernel a (H w) t ∂P := by
  let E := {z : Ω × ℝ | z.2 / H z.1 ∈ S}
  have h : MeasurableSet E := ms.preimage (measurable_snd.div (m.comp measurable_fst))
  rw [← integral_indicator_one h]
  erw [integral_prod _ ((integrable_const (1:ℝ)).indicator h)]
  have j : Integrable (fun z : Ω × ℝ => kernel a (H z.1) z.2) (P.prod volume) := by
    have b : Measurable (fun z : Ω × ℝ => kernel a (H z.1) z.2) :=
      (m.comp measurable_fst).mul ((measurable_gaussianPDFReal _ _).comp (by fun_prop))
    rw [integrable_prod_iff b.aestronglyMeasurable]
    constructor
    · filter_upwards [p] with w hw
      exact Integrable.of_integral_ne_zero (by rw [normalized a _ hw]; norm_num)
    · apply (integrable_const (1:ℝ)).congr
      filter_upwards [p] with w hw
      have n : ∀ t, ‖kernel a (H w) t‖ = kernel a (H w) t := fun t =>
        Real.norm_of_nonneg (mul_nonneg hw.le (gaussianPDFReal_nonneg _ _ _))
      simp only [n,normalized a _ hw]
  have k := j.mono_measure (Measure.prod_mono (le_refl P)
    (Measure.restrict_le_self (μ := volume) (s := S)))
  erw [← integral_integral_swap (f := fun w t => kernel a (H w) t) k]
  apply integral_congr_ae
  filter_upwards [p] with w hw
  exact (integral_indicator_one (μ := gaussianReal a 1)
    (ms.preimage (measurable_id.div_const (H w)))).trans (scale a _ hw S ms)

/-- Normalize the two restricted integrals before taking the ratio.
    The posterior is the likelihood reweighting of the original prior. -/
theorem evidence (L : Ω → ℝ) (A : Set Ω) (m : MeasurableSet A)
    (i : Integrable L P) (p : 0 < P.real A) (q : P.real A < 1)
    (x : 0 < ∫ w in A, L w ∂P) (y : 0 < ∫ w in Aᶜ, L w ∂P) :
    let post := (∫ w in A, L w ∂P) / ∫ w, L w ∂P
    let inside := (∫ w in A, L w ∂P) / P.real A
    let outside := (∫ w in Aᶜ, L w ∂P) / P.real Aᶜ
    post/(1-post) = (inside/outside)*(P.real A/P.real Aᶜ) := by
  dsimp
  rw [setIntegral_compl m i] at y ⊢
  rw [measureReal_compl m,probReal_univ]
  have z := sub_pos.mpr q
  have h : 0 < ∫ w, L w ∂P := by linarith
  have b : 1-(∫ w in A, L w ∂P)/(∫ w, L w ∂P) =
      ((∫ w, L w ∂P)-(∫ w in A, L w ∂P))/(∫ w, L w ∂P) := by field_simp
  rw [b,div_div_div_cancel_right₀ h.ne']
  field_simp

theorem raw (δ d s h : ℝ) (hs : 0 < s) (hh : 0 < h) :
    |δ * (s/h)| < d ↔ |δ| < d/s*h := by
  rw [abs_mul,abs_of_pos (div_pos hs hh),← lt_div_iff₀ (div_pos hs hh),
    div_div_eq_mul_div,div_mul_eq_mul_div]

theorem different :
    |(1:ℝ)| < 2/1 ∧ ¬ |(1:ℝ)*(1/(1/3))| < 2 := by norm_num

end
end TopicsSampling.Equivalence
