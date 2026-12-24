module
public import TopicsSampling.ForestMeans

@[expose] public section
open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Real Topology
namespace TopicsSampling.Forest
noncomputable section

abbrev N := gaussianReal 0 1

theorem absMoment (s : ℝ) (hs : -1 < s) :
    Integrable (fun x : ℝ => |x| ^ s) N := by
  rw [N,gaussianReal_of_var_ne_zero _ (by norm_num : (1:NNReal) ≠ 0),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF,smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  have e (x : ℝ) : 1 / √(2*π) * exp (-(x^2)/2) * |x|^s =
      1 / √(2*π) * (|x|^s * exp (-(1/2) * x^2)) := by
    rw [show -(x^2)/2 = -(1/2) * x^2 by ring]
    ring
  simp only [one_div] at e
  simp_rw [e]
  apply Integrable.const_mul
  rw [← integrableOn_univ,← @Iio_union_Ici _ _ (0:ℝ),integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  have h : IntegrableOn (fun x : ℝ => |x|^s * exp (-(1/2)*x^2)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2) hs).congr_fun
      (fun x hx => ?_) measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.mp hx)]
  simp only [one_div] at h
  refine ⟨?_,h⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def,abs_neg,neg_sq,neg_preimage,neg_Iio,neg_zero] using h

theorem sqBound (x : ℝ) :
    (log (x^2))^2 ≤ 64 * (|x|^((1:ℝ)/2) + |x|^(-(1:ℝ)/2)) := by
  have aux (a : ℝ) : (|x|^a)^2 = |x|^(a*2) := by
    rw [Real.rpow_mul (abs_nonneg x),Real.rpow_two]
  have hi := log_le_rpow_div (abs_nonneg x) (show (0:ℝ) < 1/4 by norm_num)
  have lo := neg_rpow_div_le_log (abs_nonneg x) (show (0:ℝ) < 1/4 by norm_num)
  rw [log_pow,← Real.log_abs x]
  norm_num only [Nat.cast_ofNat]
  have a := aux (1/4)
  have b := aux (-(1/4))
  rw [show (1/4:ℝ)*2 = 1/2 by norm_num] at a
  rw [show (-(1/4):ℝ)*2 = -1/2 by norm_num] at b
  rcases le_total 0 (log |x|) with l|l
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (add_nonneg l (show 0 ≤ |x|^((1:ℝ)/4)/(1/4) by positivity)),sq_nonneg (|x|^(-(1/4):ℝ))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ |x|^(-(1/4):ℝ)/(1/4) - log |x| by exact sub_nonneg.mpr (l.trans (by positivity))),sq_nonneg (|x|^((1:ℝ)/4))]

theorem logMoment : MemLp (fun x : ℝ => log (x^2)) 2 N := by
  have m : Measurable (fun x : ℝ => log (x^2)) := Real.measurable_log.comp (by fun_prop : Measurable (fun x : ℝ => x^2))
  apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
  apply Integrable.mono' (((absMoment (1/2) (by norm_num)).add
    (absMoment (-1/2) (by norm_num))).const_mul 64) (m.pow_const (2:ℕ)).aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact sqBound x

end
end TopicsSampling.Forest
