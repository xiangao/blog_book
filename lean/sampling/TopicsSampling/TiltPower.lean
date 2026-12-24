module
public import TopicsSampling.TiltEdge
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
open MeasureTheory Real Set Filter
namespace TopicsSampling.Tilt

/-- Density of the distance to one when the dose is Beta(1,b). -/
noncomputable def power (b x : ℝ) := b*x^(b-1)

theorem powerIntegral {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    (∫ t in Ioc 0 x, power b t) = x^b := by
  unfold power
  rw [integral_const_mul,← intervalIntegral.integral_of_le hx,integral_rpow
    (Or.inl (show -1 < b-1 by linarith)),sub_add_cancel,zero_rpow hb.ne']
  field_simp
  ring

theorem powerBounds {b d : ℝ} (hb : 1 ≤ b) (hd : 1 ≤ d) :
    exp (-1)/d^b ≤ mass (power b) 1 d ∧ mass (power b) 1 d ≤ b*Gamma b/d^b := by
  have bp : 0 < b := by linarith
  have dp : 0 < d := by linarith
  have gt := Gamma_pos_of_pos bp
  have j : (∫ x in Ioi 0, power b x*lap d x) = b*Gamma b/d^b := by
    unfold power lap
    simp_rw [mul_assoc,neg_mul]
    rw [integral_const_mul,integral_rpow_mul_exp_neg_mul_Ioi bp dp,one_div,inv_rpow dp.le]
    ring
  have hi : IntegrableOn (fun x => power b x*lap d x) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at j
    exact (by positivity : 0 < b*Gamma b/d^b).ne j
  have sub : Ioc 0 1 ⊆ Ioi (0:ℝ) := fun _ hx => hx.1
  have subs : Ioc 0 (1/d) ⊆ Ioc 0 1 := Ioc_subset_Ioc_right (by rw [div_le_iff₀ dp]; linarith)
  have pos (x : ℝ) (hx : 0 < x) : 0 ≤ power b x*lap d x := by unfold power lap; positivity
  constructor
  · have i : IntegrableOn (power b) (Ioc 0 (1/d)) :=
      ((continuous_rpow_const (show 0 ≤ b-1 by linarith)).const_mul b).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have h := setIntegral_mono_on (i.mul_const (exp (-1))) (hi.mono_set (subs.trans sub))
      measurableSet_Ioc (by
        intro x hx
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
          linarith [(le_div_iff₀ dp).mp hx.2])) (by have := hx.1; unfold power; positivity))
    rw [integral_mul_const,powerIntegral bp (by positivity),one_div,inv_rpow dp.le] at h
    rw [one_div] at subs
    refine le_trans (le_of_eq (by ring)) (h.trans (setIntegral_mono_set
      (hi.mono_set sub) ?_ (Eventually.of_forall fun _ => @subs _)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact pos x hx.1
  · rw [← j]
    refine setIntegral_mono_set hi ?_ (Eventually.of_forall fun _ => @sub _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact pos x hx

/-- Any real exponent above one is possible even with bounded density. -/
theorem powerGrowth {b d : ℝ} (hb : 1 ≤ b) (hd : 1 ≤ d) :
    let k := b*Gamma b
    let S := mass (power b) 1 (2*d)/(mass (power b) 1 d)^2
    exp (-1)/(2^b*k^2)*d^b ≤ S ∧ S ≤ k/(2^b*(exp (-1))^2)*d^b := by
  have bp : 0 < b := by linarith
  have dp : 0 < d := by linarith
  have gt := Gamma_pos_of_pos bp
  obtain ⟨l,u⟩ := powerBounds hb hd
  obtain ⟨a,f⟩ := powerBounds hb (show 1 ≤ 2*d by linarith)
  rw [mul_rpow (by norm_num) dp.le] at a f
  have z := lt_of_lt_of_le (by positivity : 0 < exp (-1)/d^b) l
  have t := lt_of_lt_of_le (by positivity : 0 < exp (-1)/(2^b*d^b)) a
  constructor
  · refine le_trans ?_ (div_le_div₀ t.le a (by positivity) (pow_le_pow_left₀ z.le u 2))
    exact le_of_eq (by field_simp)
  · refine le_trans (div_le_div₀ (by positivity) f (by positivity)
      (pow_le_pow_left₀ (by positivity) l 2)) ?_
    exact le_of_eq (by field_simp)

end TopicsSampling.Tilt
