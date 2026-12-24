module
public import Mathlib.MeasureTheory.Function.L2Space
public import TopicsSampling.TiltEdge

@[expose] public section
open MeasureTheory Real Set Filter
namespace TopicsSampling.Tilt

/-- Work on the scale d Z, to keep both normalizers away from zero. -/
theorem accuracy (p q : ℝ → ℝ) {H d E : ℝ} (hd : 0 < d) (hh : 0 ≤ H)
    (i : IntegrableOn (fun x => p x*lap d x) (Ioc 0 H))
    (j : IntegrableOn (fun x => q x*lap d x) (Ioc 0 H))
    (e : 0 ≤ E) (b : ∀ x ∈ Ioc 0 H, |q x-p x| ≤ E) :
    |d * mass q H d - d * mass p H d| ≤ E := by
  have k := setIntegral_mono_on (j.sub i).abs ((lapInt H d).const_mul E)
    measurableSet_Ioc (by
      intro x hx
      simp only [Pi.sub_apply,← sub_mul,abs_mul,abs_of_pos (show 0 < lap d x from exp_pos _)]
      exact mul_le_mul_of_nonneg_right (b x hx) (exp_pos _).le)
  rw [integral_const_mul,area hd hh] at k
  have a := abs_integral_le_integral_abs.trans k
  simp only [Pi.sub_apply] at a
  rw [integral_sub j i] at a
  rw [← mul_sub,abs_mul,abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_left a hd.le).trans ?_
  field_simp
  nlinarith [mul_nonneg e (exp_pos (-(d*H))).le]

theorem outcomeError {p q u v P M B C : ℝ}
    (hp : |q-p| ≤ P) (hu : |v-u| ≤ M) (hq : |q| ≤ C) (hb : |u| ≤ B) :
    |q*v-p*u| ≤ B*P+C*M := by
  rw [show q*v-p*u = u*(q-p)+q*(v-u) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hb hp (abs_nonneg _) ((abs_nonneg _).trans hb))
    (mul_le_mul hq hu (abs_nonneg _) ((abs_nonneg _).trans hq))

/-- Z and N are the true scaled moments. Q and T are their estimates.
    The error is the conditional drift of the fitted one-step score. -/
theorem driftBound {Z N Q T c P M B C : ℝ} (hc : 0 < c) (hq : c/2 ≤ Q)
    (z : |Q-Z| ≤ P) (m : |T-N| ≤ B*P+C*M) (b : |N/Z| ≤ B) (hz : 0 < Z) :
    |(1-Z/Q)*(T/Q-N/Z)| ≤ (4/c^2)*(2*B*P^2+C*(P*M)) := by
  have h : 0 < Q := by linarith
  have a : |(T-N)-(Q-Z)*(N/Z)| ≤ 2*B*P+C*M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul z b (abs_nonneg _) ((abs_nonneg _).trans z)]
  rw [show (1-Z/Q)*(T/Q-N/Z) = (Q-Z)*((T-N)-(Q-Z)*(N/Z))/Q^2 by field_simp; ring,
    abs_div,abs_mul,abs_of_pos (by positivity : 0 < Q^2)]
  have g := mul_le_mul z a (abs_nonneg _) ((abs_nonneg _).trans z)
  refine (div_le_div₀ ((by positivity : 0 ≤ |Q-Z| * |(T-N)-(Q-Z)*(N/Z)|).trans g)
    g (by positivity) (pow_le_pow_left₀ (by positivity) hq 2)).trans ?_
  exact le_of_eq (by field_simp; ring)

/-- Across histories use the L² norms of the two uniform error envelopes. -/
theorem aggregate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : ℝ} {P M D : Ω → ℝ} (hb : 0 ≤ B)
    (p : 0 ≤ᵐ[μ] P) (m : 0 ≤ᵐ[μ] M) (ip : MemLp P 2 μ) (im : MemLp M 2 μ)
    (i : Integrable D μ) (b : ∀ᵐ x ∂μ, |D x| ≤ A*(P x)^2 + B*(P x*M x)) :
    |∫ x, D x ∂μ| ≤ A*(∫ x, (P x)^2 ∂μ) +
      B*(√(∫ x, (P x)^2 ∂μ) * √(∫ x, (M x)^2 ∂μ)) := by
  have a := integral_mul_le_Lp_mul_Lq_of_nonneg HolderConjugate.two_two p m
    (by simpa using ip) (by simpa using im)
  norm_num [← sqrt_eq_rpow] at a
  have j : Integrable (fun x => P x*M x) μ := ip.integrable_mul im
  have k := integral_mono_ae i.abs ((ip.integrable_sq.const_mul A).add (j.const_mul B)) b
  simp only [Pi.add_apply] at k
  rw [integral_add (ip.integrable_sq.const_mul A) (j.const_mul B),integral_const_mul,
    integral_const_mul] at k
  exact abs_integral_le_integral_abs.trans
    (k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left a hb)))

end TopicsSampling.Tilt
