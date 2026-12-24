module
public import TopicsSampling.LoggedAssignment

@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal
namespace TopicsSampling.Logged
noncomputable section

def baseline (a x : ℝ) := log ((a+x)^2+0.01)
def mean (v : ℝ≥0) (a : ℝ) := ∫ x, baseline a x ∂gaussianReal 0 v

theorem finiteMean (v : ℝ≥0) (a : ℝ) : Integrable (baseline a) (gaussianReal 0 v) := by
  have i : MemLp (fun x : ℝ => a+x) 2 (gaussianReal 0 v) :=
    (memLp_const _).add (memLp_id_gaussianReal' 2 (by norm_num))
  refine (i.integrable_sq.add (integrable_const |log 0.01|)).mono'
    (Measurable.aestronglyMeasurable (by unfold baseline; fun_prop)) (ae_of_all _ fun x => ?_)
  simp only [baseline, Real.norm_eq_abs, Pi.add_apply]
  have h := log_le_sub_one_of_pos (by positivity : 0 < (a+x)^2+0.01)
  have k := log_le_log (by norm_num : (0:ℝ) < 0.01)
    (show 0.01 ≤ (a+x)^2+0.01 by nlinarith)
  exact abs_le.mpr ⟨by linarith [neg_le_abs (log 0.01),sq_nonneg (a+x)],
    by linarith [abs_nonneg (log 0.01)]⟩

theorem weighted {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    Integrable (fun x => gaussianPDFReal 0 v x * baseline a x) := by
  have i := finiteMean v a
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF _ _).aemeasurable
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at i
  simpa using i

theorem density {v : ℝ≥0} (hv : v ≠ 0) {x y : ℝ} (h : x^2 < y^2) :
    gaussianPDFReal 0 v y < gaussianPDFReal 0 v x := by
  have pos := NNReal.coe_pos.mpr (pos_of_ne_zero hv)
  simp only [gaussianPDFReal,sub_zero]
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr
    (div_lt_div_of_pos_right (neg_lt_neg h) (by positivity))) (by positivity)

/-- Reflect the Gaussian innovation about -(a+b)/2. The log differences
    switch sign and the larger density multiplies the positive one. -/
theorem increasing {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (h : a^2 < b^2) :
    mean v a < mean v b := by
  let d := gaussianPDFReal 0 v
  let f := fun x => d x * baseline b x - d x * baseline a x
  have i : Integrable f := (weighted hv b).sub (weighted hv a)
  have ae : ∀ᵐ x : ℝ, x ≠ (-a-b)/2 := by simp [ae_iff]
  have order : ∀ᵐ x : ℝ, -f (-a-b-x) < f x := by
    filter_upwards [ae] with x hx
    have e : baseline a (-a-b-x) = baseline b x := by
      unfold baseline
      rw [show a+(-a-b-x) = -(b+x) by ring,neg_sq]
    have g : baseline b (-a-b-x) = baseline a x := by
      unfold baseline
      rw [show b+(-a-b-x) = -(a+x) by ring,neg_sq]
    have prod : 0 < ((b+x)^2-(a+x)^2)*((-a-b-x)^2-x^2) := by
      rw [show ((b+x)^2-(a+x)^2)*((-a-b-x)^2-x^2) = (b^2-a^2)*(2*x+a+b)^2 by ring]
      exact mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero (by intro z;apply hx;linarith))
    dsimp only [f]
    rw [e,g]
    rcases mul_pos_iff.mp prod with ⟨p,q⟩|⟨p,q⟩
    · have r : baseline a x < baseline b x := log_lt_log (by positivity) (by linarith)
      have s : d (-a-b-x) < d x := density hv (by linarith)
      nlinarith only [mul_pos (sub_pos.mpr r) (sub_pos.mpr s)]
    · have r : baseline b x < baseline a x := log_lt_log (by positivity) (by linarith)
      have s : d x < d (-a-b-x) := density hv (by linarith)
      nlinarith only [mul_pos (sub_pos.mpr r) (sub_pos.mpr s)]
  have z := strict (i.comp_sub_left (-a-b)).neg i order
  simp only [Pi.neg_apply,integral_neg,integral_sub_left_eq_self] at z
  unfold mean
  rw [integral_gaussianReal_eq_integral_smul hv,integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  rw [← sub_pos,← integral_sub (weighted hv b) (weighted hv a)]
  change 0 < ∫ x, f x
  linarith

end
end TopicsSampling.Logged
