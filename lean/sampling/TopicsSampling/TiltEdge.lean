module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
open MeasureTheory Real Set Filter
namespace TopicsSampling.Tilt

/-- Exact exponential integral used by the cell approximation. -/
theorem exponential (a b d : ℝ) (hd : d ≠ 0) :
    (∫ x in a..b, exp (d*x)) = (exp (d*b)-exp (d*a))/d := by
  have h (x : ℝ) : HasDerivAt (fun z => exp (d*z)/d) (exp (d*x)) x := by
    simpa [hd] using (((hasDerivAt_id' x).const_mul d).exp.div_const d)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem cell (a h d : ℝ) (hd : d ≠ 0) (hh : h ≠ 0) :
    (∫ x in a-h..a+h, exp (d*x))/(2*h) =
      exp (d*a) * (sinh (d*h)/(d*h)) := by
  rw [exponential _ _ _ hd,mul_add,mul_sub,exp_add,sub_eq_add_neg (d*a),
    exp_add,sinh_eq]
  field_simp

/-- Use distance x to the endpoint, or to the target on one
    side of a reflected tilt. Scaling removes the factor exp(d*end). -/
noncomputable def lap (d x : ℝ) := exp (-d*x)
noncomputable def mass (p : ℝ → ℝ) (H d : ℝ) :=
  ∫ x in Ioc 0 H, p x * lap d x

theorem decay {d H : ℝ} (_hd : 0 < d) (h : 1 ≤ d*H) : exp (-d*H) ≤ 1/2 := by
  rw [neg_mul,exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (d*H)])

theorem area {d H : ℝ} (hd : 0 < d) (hh : 0 ≤ H) :
    (∫ x in Ioc 0 H, lap d x) = (1-exp (-d*H))/d := by
  unfold lap
  rw [← intervalIntegral.integral_of_le hh,exponential _ _ _ (neg_ne_zero.mpr hd.ne'),
    mul_zero,exp_zero]; ring

theorem moment {d H : ℝ} (hd : 0 < d) (hh : 0 ≤ H) :
    (∫ x in Ioc 0 H, x*lap d x) = (1-(1+d*H)*exp (-d*H))/d^2 := by
  have h (x : ℝ) : HasDerivAt (fun z => -(1+d*z)*exp (-d*z)/d^2) (x*lap d x) x := by
    have a := (hasDerivAt_id' x).const_mul d
    convert ((a.const_add 1).neg.mul ((hasDerivAt_id' x).const_mul (-d)).exp).div_const
      (d^2) using 1
    simp only [lap,Pi.neg_apply]
    field_simp
    ring
  rw [← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      (Continuous.intervalIntegrable (by unfold lap; fun_prop) _ _),
    mul_zero,mul_zero,exp_zero]
  ring

theorem lapInt (H d : ℝ) : IntegrableOn (lap d) (Ioc 0 H) :=
  (show Continuous (lap d) by unfold lap; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Density upper bound and local lower bound over the last h
    units of support. There can be gaps away from this interval. -/
theorem edges (p : ℝ → ℝ) {c C h H d : ℝ} (hd : 0 < d) (hh : 0 < h)
    (leH : h ≤ H) (inside : 1 ≤ d*h) (lo : 0 < c) (hi : 0 < C)
    (nonneg : ∀ x ∈ Ioc 0 H, 0 ≤ p x)
    (low : ∀ x ∈ Ioc 0 h, c ≤ p x) (high : ∀ x ∈ Ioc 0 H, p x ≤ C)
    (i : IntegrableOn (fun x => p x*lap d x) (Ioc 0 H)) :
    c/(2*d) ≤ mass p H d ∧ mass p H d ≤ C/d := by
  have sub : Ioc 0 h ⊆ Ioc 0 H := Ioc_subset_Ioc_right leH
  have pos (x : ℝ) : 0 ≤ lap d x := (exp_pos _).le
  have j (b u : ℝ) : IntegrableOn (fun x => b*lap d x) (Ioc 0 u) :=
    Integrable.const_mul (lapInt u d) b
  constructor
  · have a := setIntegral_mono_on (j c h) (i.mono_set sub) measurableSet_Ioc
      (fun x hx => mul_le_mul_of_nonneg_right (low x hx) (pos x))
    rw [integral_const_mul,area hd hh.le] at a
    refine le_trans ?_ (a.trans (setIntegral_mono_set i ?_ (Eventually.of_forall fun _ => @sub _)))
    · field_simp
      have de := decay hd inside
      rw [neg_mul] at de
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact mul_nonneg (nonneg x hx) (pos x)
  · have a := setIntegral_mono_on i (j C H) measurableSet_Ioc
      (fun x hx => mul_le_mul_of_nonneg_right (high x hx) (pos x))
    rw [integral_const_mul,area hd (hh.le.trans leH)] at a
    exact a.trans (by field_simp; linarith [exp_pos (-(d*H))])

/-- Expected squared likelihood ratio. Squaring the numerator
    doubles the tilt in the unnormalized integral. -/
theorem second (p : ℝ → ℝ) (H d : ℝ) :
    (∫ x in Ioc 0 H, p x*(lap d x/mass p H d)^2) =
      mass p H (2*d)/(mass p H d)^2 := by
  have e (x : ℝ) : (lap d x)^2 = lap (2*d) x := by
    unfold lap; rw [sq,← exp_add]; congr 1; ring
  simp_rw [div_pow,e,← mul_div_assoc]
  rw [integral_div]
  rfl

/-- Constants in the growth rate are uniform in the history whenever
    the edge bounds are. -/
theorem growth {Z T d c C : ℝ} (hd : 0 < d) (hc : 0 < c) (hC : 0 < C)
    (b : c/(2*d) ≤ Z) (a : Z ≤ C/d)
    (f : c/(2*(2*d)) ≤ T) (g : T ≤ C/(2*d)) :
    c*d/(4*C^2) ≤ T/Z^2 ∧ T/Z^2 ≤ 2*C*d/c^2 := by
  have hZ : 0 < Z := lt_of_lt_of_le (by positivity) b
  have hT : 0 < T := lt_of_lt_of_le (by positivity) f
  constructor
  · refine le_trans ?_ (div_le_div₀ hT.le f (by positivity)
      (pow_le_pow_left₀ hZ.le a 2))
    exact le_of_eq (by field_simp; ring)
  · refine le_trans (div_le_div₀ (by positivity) g (by positivity)
      (pow_le_pow_left₀ (by positivity) b 2)) ?_
    exact le_of_eq (by field_simp)

/-- One-sided bias when the conditional response is Lipschitz at
    the target, which is at distance zero. No derivative is assumed. -/
theorem lip (p u : ℝ → ℝ) {c C L H d : ℝ} (hd : 0 < d) (hh : 0 ≤ H)
    (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (lower : c/(2*d) ≤ mass p H d)
    (upper : ∀ x ∈ Ioc 0 H, |p x| ≤ C)
    (smooth : ∀ x ∈ Ioc 0 H, |u x-u 0| ≤ L*x)
    (i : IntegrableOn (fun x => p x*lap d x) (Ioc 0 H))
    (j : IntegrableOn (fun x => p x*lap d x*u x) (Ioc 0 H)) :
    |(∫ x in Ioc 0 H, p x*lap d x*u x)/mass p H d-u 0| ≤ 2*C*L/(c*d) := by
  have hz : 0 < mass p H d := lt_of_lt_of_le (by positivity) lower
  have b : IntegrableOn (fun x => C*L*(x*lap d x)) (Ioc 0 H) :=
    (show Continuous _ by unfold lap; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h : IntegrableOn (fun x => p x*lap d x*u x-p x*lap d x*u 0) (Ioc 0 H) :=
    j.sub (Integrable.mul_const i _)
  have k := setIntegral_mono_on (Integrable.abs h) b measurableSet_Ioc (by
    intro x hx
    rw [← mul_sub,abs_mul,abs_mul,abs_of_pos (show 0 < lap d x from exp_pos _)]
    convert mul_le_mul (mul_le_mul_of_nonneg_right (upper x hx)
      (show 0 ≤ lap d x from (exp_pos _).le)) (smooth x hx)
      (abs_nonneg _) (mul_nonneg hC (show 0 ≤ lap d x from (exp_pos _).le)) using 1
    ring)
  rw [integral_const_mul,moment hd hh] at k
  have z := abs_integral_le_integral_abs.trans k
  rw [integral_sub j (Integrable.mul_const i (u 0)),integral_mul_const] at z
  rw [div_sub' hz.ne',abs_div,abs_of_pos hz]
  refine (div_le_div₀ ?_ z (by positivity) lower).trans ?_
  · exact le_trans (abs_nonneg _) z
  · have e : (1-(1+d*H)*exp (-d*H))/d^2 ≤ 1/d^2 :=
      div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity))
      (by positivity)) ?_
    exact le_of_eq (by field_simp)

/-- Combine both sides of a reflected tilt with their original
    probability weights. -/
theorem reflect {a b y w B : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1)
    (ha : |a-y| ≤ B) (hb : |b-y| ≤ B) : |w*a+(1-w)*b-y| ≤ B := by
  rw [show w*a+(1-w)*b-y = w*(a-y)+(1-w)*(b-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg (sub_nonneg.mpr hu)]
  nlinarith [mul_le_mul_of_nonneg_left ha hw,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu)]

end TopicsSampling.Tilt
