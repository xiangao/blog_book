module
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TopicsSampling.Tilt
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Two measurable regions separated by a gap in the dose. Compare
    all the mass below a with any positive mass at or above b. -/
theorem tailBound {A : Ω → ℝ} {d a b : ℝ} (hd : 0 ≤ d) (m : Measurable A)
    (hi : Integrable (fun x => exp (d*A x)) P) (p : 0 < P.real {x | b ≤ A x}) :
    (P.tilted (fun x => d*A x)).real {x | A x ≤ a} ≤
      exp (-(d*(b-a))) / P.real {x | b ≤ A x} := by
  let L := {x | A x ≤ a}
  let U := {x | b ≤ A x}
  have h := setIntegral_mono_on (integrable_const (μ:=P) (exp (d*b))).integrableOn
    (hi.integrableOn (s:=U)) (measurableSet_le measurable_const m)
    (fun x hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hd))
  rw [setIntegral_const,smul_eq_mul] at h
  have z := h.trans (setIntegral_le_integral hi (ae_of_all _ (fun _ => (exp_pos _).le)))
  have l := setIntegral_mono_on (hi.integrableOn (s:=L))
    (integrable_const (exp (d*a))).integrableOn (measurableSet_le m measurable_const)
    (fun x hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hd))
  rw [setIntegral_const,smul_eq_mul] at l
  have t := l.trans (mul_le_of_le_one_left (exp_pos _).le measureReal_le_one)
  have pos : 0 < P.real U*exp (d*b) := mul_pos p (exp_pos _)
  have g : 0 ≤ ∫ x in L, exp (d*A x) ∂P := integral_nonneg (fun _ => (exp_pos _).le)
  rw [Measure.real,tilted_apply_eq_ofReal_integral,integral_div,
    ENNReal.toReal_ofReal (div_nonneg g (pos.le.trans z))]
  refine (div_le_div₀ (exp_pos _).le t pos z).trans ?_
  rw [show -(d*(b-a)) = d*a-d*b by ring,exp_sub]
  exact le_of_eq (by unfold U; ring)

/-- For every a strictly below the essential supremum, take b between
    a and the supremum. The top dose itself need never be observed. -/
theorem concentration {A : Ω → ℝ} {a b : ℝ} (h : a < b) (m : Measurable A)
    (hi : ∀ d : ℝ, 0 ≤ d → Integrable (fun x => exp (d*A x)) P)
    (p : 0 < P.real {x | b ≤ A x}) :
    Tendsto (fun d : ℝ => (P.tilted (fun x => d*A x)).real {x | A x ≤ a}) atTop (𝓝 0) := by
  have k := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_mul_const (sub_pos.mpr h)))).div_const (P.real {x | b ≤ A x})
  rw [zero_div] at k
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ k
  filter_upwards [eventually_ge_atTop 0] with d hd
  exact tailBound hd m (hi d hd) p

end TopicsSampling.Tilt
