module
public import TopicsSampling.MarginWald

@[expose] public section
open Real
namespace TopicsSampling.Margins
open Logit

noncomputable def gap (a b c d x : ℝ) :=
  prob (a+b*x+c+x*d) - prob (a+b*x)

theorem positiveGap (a b c d x : ℝ) (hd : d < 0) :
    0 < gap a b c d x ↔ x < -c/d := by
  rw [gap,sub_pos,lt_div_iff_of_neg hd]
  have mono : StrictMono prob := by
    apply strictMono_of_deriv_pos
    intro z
    rw [(probabilityDerivative _).deriv]
    have h : prob z < 1 := inv_lt_one_of_one_lt₀ (by linarith [exp_pos (-z)])
    exact mul_pos (by unfold prob; positivity) (sub_pos.mpr h)
  rw [mono.lt_iff_lt]
  constructor <;> intro h <;> linarith

theorem ageSlope (a b c d x : ℝ) :
    HasDerivAt (gap a b c d)
      (density (a+b*x+c+x*d)*(b+d)-density (a+b*x)*b) x := by
  have m : HasDerivAt (fun t => a+b*t) b x := by
    simpa using ((hasDerivAt_id' x).const_mul b).const_add a
  have f : HasDerivAt (fun t => a+b*t+c+t*d) (b+d) x := by
    simpa using (m.add_const c).fun_add ((hasDerivAt_id' x).mul_const d)
  exact ((probabilityDerivative _).comp x f).sub ((probabilityDerivative _).comp x m)

/-- Negative product coefficient with a rising risk difference.
    At zero, the male index is -log 9 and the female index is zero. -/
theorem rising :
    (-1:ℝ) < 0 ∧ 0 < deriv (gap (-log 9) 2 (log 9) (-1)) 0 := by
  rw [(ageSlope _ _ _ _ _).deriv]
  simp [density,prob,exp_log]
  norm_num

open MeasureTheory ProbabilityTheory

/-- Nearby evaluations of one fitted line can be negatively correlated.
    The intercept at the pivot is fixed and the slope has unit variance. -/
theorem pivot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Z : Ω → ℝ) (hz : Var[Z; P] = 1) (hm : AEMeasurable Z P) (x y : ℝ) :
    cov[fun ω => x*Z ω, fun ω => y*Z ω; P] = x*y ∧
    Var[fun ω => x*Z ω; P] = x^2 ∧ Var[fun ω => y*Z ω; P] = y^2 := by
  rw [covariance_const_mul_left,covariance_const_mul_right,covariance_self hm,
    variance_const_mul,variance_const_mul,hz]
  simp
theorem nearby (ε : ℝ) (h : 0 < ε) :
    ∃ x y : ℝ, x < y ∧ y-x < ε ∧
      (x^2 > 0 ∧ y^2 > 0 ∧ x*y < 0 ∧ (y-x)^2 > x^2+y^2) := by
  refine ⟨-ε/4, ε/4, by linarith,by linarith,?_⟩
  have : 0 < ε^2 := by positivity
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

end TopicsSampling.Margins
