import Mathlib

namespace TopicsLean.Probit
open ProbabilityTheory MeasureTheory Set Real

/-- Chapter 5. Given a normal log index, exponentiating its mean
    omits a variance correction. -/
theorem normalBaseline {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (η : Ω → ℝ) (μ : ℝ) (v : NNReal) (h : P.map η = gaussianReal μ v) :
    (∫ ω, exp (η ω) ∂P) = exp (μ + v/2) := by
  simpa [mgf] using mgf_gaussianReal h 1

/-- Chapter 10. Define the response curve directly from the standard
    normal density, so the derivative requires no link assumption. -/
noncomputable def Φ (x : ℝ) := ∫ t in Iic x, gaussianPDFReal 0 1 t

theorem cdfDerivative (x : ℝ) : HasDerivAt Φ (gaussianPDFReal 0 1 x) x := by
  have hc : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have eq : Φ = fun z => (∫ t in (0:ℝ)..z, gaussianPDFReal 0 1 t) + Φ 0 := by
    funext z
    apply sub_eq_iff_eq_add.mp
    exact intervalIntegral.integral_Iic_sub_Iic
      (integrable_gaussianPDFReal 0 1).integrableOn (integrable_gaussianPDFReal 0 1).integrableOn
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem partialEffect (z b : ℝ) :
    HasDerivAt (fun t => Φ (z+b*t)) (gaussianPDFReal 0 1 z*b) 0 := by
  simpa [Function.comp_def] using (cdfDerivative (z+b*0)).comp 0
    (((hasDerivAt_id' (0:ℝ)).const_mul b).const_add z)

/-- Changing one period and recomputing the mean differs from
    holding the generated mean fixed. -/
theorem recompute (z b c N : ℝ) :
    HasDerivAt (fun t => Φ (z+b*t+c*(t/N)))
      (gaussianPDFReal 0 1 z*(b+c/N)) 0 := by
  convert partialEffect z (b+c/N) using 1
  funext t
  congr 1
  ring

/-- Given the history, a symmetric two-point residual and a zero
    residual both have mean zero. At index zero, integrating the slope
    under the first law yields a strictly smaller derivative. -/
theorem sameMeanDifferentSlope :
    HasDerivAt (fun t => (Φ (-1+t)+Φ (1+t))/2) (gaussianPDFReal 0 1 1) 0 ∧
    HasDerivAt Φ (gaussianPDFReal 0 1 0) 0 ∧
    gaussianPDFReal 0 1 1 < gaussianPDFReal 0 1 0 := by
  have sym : gaussianPDFReal 0 1 (-1) = gaussianPDFReal 0 1 1 := by
    norm_num [gaussianPDFReal]
  refine ⟨?_,cdfDerivative 0,?_⟩
  · have h := ((partialEffect (-1) 1).add (partialEffect 1 1)).div_const 2
    rw [sym] at h
    simpa [show (gaussianPDFReal 0 1 1 + gaussianPDFReal 0 1 1)/2 =
      gaussianPDFReal 0 1 1 by ring] using h
  · unfold gaussianPDFReal
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [exp_lt_exp]
    norm_num

end TopicsLean.Probit
