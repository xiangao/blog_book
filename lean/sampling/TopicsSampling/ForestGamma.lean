module
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Real Topology
namespace TopicsSampling.Forest
noncomputable section

theorem halfLog :
    (∫ x : ℝ in Ioi 0, log (x^2) * exp (-(x^2))) =
      -√π * (eulerMascheroniConstant + 2 * log 2) / 2 := by
  have h := (Real.hasDerivAt_Gamma_of_pos (by norm_num : (0:ℝ) < 1/2)).unique
    Real.hasDerivAt_Gamma_one_half
  rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two] at h
  rw [eq_div_iff (two_ne_zero' ℝ),← h,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have a : (x ^ (2 : ℝ)) ^ (1 / (2 : ℝ) - 1) = x⁻¹ := by
    rw [← rpow_mul (le_of_lt hx)]
    norm_num
    rw [rpow_neg (le_of_lt hx),rpow_one]
  rw [smul_eq_mul,a]
  norm_num
  have p : 0 < x := hx
  field_simp

theorem hingeArea : (∫ x : ℝ in Ioi 0, x * exp (-(x^2))) = 1/2 := by
  have h := integral_exp_neg_Ioi_zero
  rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two] at h
  rw [eq_div_iff (two_ne_zero' ℝ),← h,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  norm_num
  ring

theorem scaledLog :
    (∫ x : ℝ in Ioi 0, log ((√2*x)^2) * exp (-(x^2))) =
      -√π * (eulerMascheroniConstant + log 2) / 2 := by
  have ih : IntegrableOn (fun x : ℝ => log (x^2) * exp (-(x^2))) (Ioi 0) := by
    by_contra no
    have h := halfLog
    rw [integral_undef no] at h
    have a := Real.one_half_lt_eulerMascheroniConstant
    have l : 0 < log 2 := log_pos (by norm_num)
    have p : 0 < eulerMascheroniConstant := by linarith
    have z : 0 < √π * (eulerMascheroniConstant + 2 * log 2) := by positivity
    linarith
  have h : (∫ x : ℝ in Ioi 0, exp (-(x^2))) = √π/2 := by
    simpa using integral_gaussian_Ioi 1
  have i : IntegrableOn (fun x : ℝ => exp (-(x^2))) (Ioi 0) :=
    (show Integrable (fun x : ℝ => exp (-(x^2))) by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  have e : (∫ x : ℝ in Ioi 0, log ((√2*x)^2) * exp (-(x^2))) =
      ∫ x : ℝ in Ioi 0, log 2 * exp (-(x^2)) + log (x^2) * exp (-(x^2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have p : 0 < x := hx
    rw [mul_pow,sq_sqrt (by norm_num),Real.log_mul (by norm_num) (by positivity),add_mul]
  rw [e,integral_add (i.const_mul _) ih,integral_const_mul,h,halfLog]
  ring

end
end TopicsSampling.Forest
