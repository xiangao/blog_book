module
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal
namespace TopicsSampling.Logged
noncomputable section

abbrev N := gaussianReal 0 1

theorem strict {μ : Measure ℝ} [NeZero μ] {f g : ℝ → ℝ}
    (i : Integrable f μ) (j : Integrable g μ) (h : ∀ᵐ x ∂μ, f x < g x) :
    (∫ x, f x ∂μ) < (∫ x, g x ∂μ) := by
  have pos : ∀ᵐ x ∂μ, 0 < g x - f x := h.mono fun _ a => sub_pos.mpr a
  rw [← sub_pos,← integral_sub j i]
  refine lt_of_le_of_ne (integral_nonneg_of_ae (pos.mono fun _ a => a.le)) fun z => ?_
  have e := (integral_eq_zero_iff_of_nonneg_ae
    (f:=fun x => g x - f x) (pos.mono fun _ a => a.le) (j.sub i)).mp z.symm
  obtain ⟨_,a,b⟩ := (pos.and e).exists
  exact a.ne b.symm

def assign (w u : ℝ) := 1 / (1+(w^2+0.01)*exp u)
def propensity (w : ℝ) := ∫ u, assign w u ∂N

theorem interior (w u : ℝ) : 0 < assign w u ∧ assign w u < 1 := by
  unfold assign
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr
    (by linarith [show 0 < (w^2+0.01)*exp u by positivity])⟩

theorem finite (w : ℝ) : Integrable (assign w) N :=
  (integrable_const (1:ℝ)).mono' (by unfold assign; exact Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u => by
    rw [norm_of_nonneg (interior w u).1.le]
    exact (interior w u).2.le)

theorem overlap (w : ℝ) : 0 < propensity w ∧ propensity w < 1 := by
  constructor
  · simpa [propensity] using strict (integrable_const 0) (finite w)
      (ae_of_all _ fun u => (interior w u).1)
  · simpa [propensity] using strict (finite w) (integrable_const (1:ℝ))
      (ae_of_all _ fun u => (interior w u).2)

theorem decreasing {w v : ℝ} (h : w^2 < v^2) : propensity v < propensity w := by
  apply strict (finite v) (finite w)
  exact ae_of_all _ fun u => one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_right (mul_lt_mul_of_pos_right (by linarith) (exp_pos u)) _)

theorem bound (w : ℝ) : propensity w < exp (1/2)/(w^2+0.01) := by
  have h : (∫ u, exp (-1 * u) ∂N) = exp (1/2) := by
    simpa [mgf] using mgf_gaussianReal (X:=id) (μ:=0) (v:=1) (p:=N) (by simp [N]) (-1)
  rw [← h,← integral_div]
  apply strict (finite w) ((integrable_exp_mul_gaussianReal _).div_const _)
  refine ae_of_all _ fun u => ?_
  rw [neg_one_mul,exp_neg,inv_eq_one_div]
  unfold assign
  field_simp
  linarith

theorem noFloor (c : ℝ) (h : 0 < c) :
    ∀ᶠ r in atTop, ∀ w : ℝ, r ≤ |w| → propensity w < c := by
  filter_upwards [eventually_ge_atTop (√(exp (1/2)/c))] with r hr w hw
  have a := pow_le_pow_left₀ (sqrt_nonneg _) (hr.trans hw) 2
  rw [sq_sqrt (by positivity),sq_abs,div_le_iff₀ h] at a
  exact (bound w).trans ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))

end
end TopicsSampling.Logged
