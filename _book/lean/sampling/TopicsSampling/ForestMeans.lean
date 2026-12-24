module
public import TopicsSampling.ForestGamma

@[expose] public section
open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Real Topology
namespace TopicsSampling.Forest
noncomputable section

theorem scale (f : ℝ → ℝ) :
    (∫ x : ℝ in Ioi 0, gaussianPDFReal 0 1 x * f x) =
      (∫ x : ℝ in Ioi 0, f (√2*x) * exp (-(x^2)))/(√π) := by
  have a := integral_comp_mul_left_Ioi' (fun x => gaussianPDFReal 0 1 x * f x)
    0 (by positivity : 0 < √2)
  rw [mul_zero,smul_eq_mul] at a
  rw [← a,← integral_const_mul,← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_pow,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show -(2*x^2)/2 = -(x^2) by ring]
  field_simp

theorem join (g : ℝ → ℝ) (a : ℝ) (ne : a ≠ 0)
    (h : (∫ x in Ioi 0, g x) = a) (ev : ∀ x, g (-x) = g x) :
    (∫ x, g x) = a+a := by
  have hl : (∫ x in Iic 0, g x) = a := by
    simpa only [neg_zero,ev,h] using (integral_comp_neg_Ioi 0 g).symm
  have i : IntegrableOn g (Iic 0) := by
    by_contra no
    exact ne (hl.symm.trans (integral_undef no))
  have j : IntegrableOn g (Ioi 0) := by
    by_contra no
    exact ne (h.symm.trans (integral_undef no))
  rw [← intervalIntegral.integral_Iic_add_Ioi i j,hl,h]

theorem logMean :
    (∫ (x : ℝ), log (x^2) ∂gaussianReal 0 1) = -eulerMascheroniConstant - log 2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp only [smul_eq_mul]
  have h := scale (fun x => log (x^2))
  rw [scaledLog] at h
  have l : 0 < log 2 := log_pos (by norm_num)
  have p : 0 < eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
  have nz : -√π * (eulerMascheroniConstant + log 2) / 2 / √π ≠ 0 := by
    rw [neg_mul,neg_div,neg_div,neg_ne_zero]
    positivity
  rw [join _ _ nz h (by intro x; simp [gaussianPDFReal])]
  field_simp
  ring

theorem hingeMean :
    (∫ x, max x 0 ∂gaussianReal 0 1) = 1/√(2*π) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp only [smul_eq_mul]
  have h := scale (fun x => x)
  simp only [mul_assoc,integral_const_mul,hingeArea] at h
  have e : (∫ x in Ioi 0, gaussianPDFReal 0 1 x * max x 0) = 1/√(2*π) := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi (f := fun x => gaussianPDFReal 0 1 x * max x 0)
      (g := fun x => gaussianPDFReal 0 1 x * x) fun x hx => by dsimp; rw [max_eq_left (le_of_lt hx)]) ?_
    rw [h,sqrt_mul (by norm_num)]
    field_simp
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have i : IntegrableOn (fun x => gaussianPDFReal 0 1 x * max x 0) (Ioi 0) := by
    by_contra no
    rw [integral_undef no] at e
    exact (by positivity : (0:ℝ) < 1/√(2*π)).ne e
  have z : ∀ x ∈ Iic (0:ℝ), gaussianPDFReal 0 1 x * max x 0 = 0 :=
    fun x hx => by rw [max_eq_right hx,mul_zero]
  have j : IntegrableOn (fun x => gaussianPDFReal 0 1 x * max x 0) (Iic 0) :=
    (integrableOn_zero (μ := volume)).congr_fun (fun x hx => (z x hx).symm) measurableSet_Iic
  rw [← intervalIntegral.integral_Iic_add_Ioi j i,e,setIntegral_eq_zero_of_forall_eq_zero z,zero_add]

theorem unbounded (m : ℝ) : ∃ x : ℝ, 0 < x ∧ log (x^2) < m := by
  refine ⟨exp ((m-1)/2),by positivity,?_⟩
  rw [sq,← exp_add,log_exp]
  linarith

end
end TopicsSampling.Forest
