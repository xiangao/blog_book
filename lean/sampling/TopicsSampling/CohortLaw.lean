module
public import TopicsSampling.WageTest

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace TopicsSampling.Cohort
noncomputable section
open TopicsSampling.Wage

variable {Ω S J : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype J]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
  {Z : J → S → ℝ} {A B C : ℕ → Ω → J → ℝ} {a b : J → ℝ}
set_option maxHeartbeats 800000

/-- Paired comparison using the same municipalities. A and B are the
    exact finite-difference coefficients on a centered moment basis.
    C uses fitted derivatives, including estimated cohort shares. -/
theorem paired (h : Sample P X Z 0)
    (ma : ∀ n, AEMeasurable (A n) P) (mb : ∀ n, AEMeasurable (B n) P)
    (mc : ∀ n, AEMeasurable (C n) P)
    (ca : ∀ᵐ w ∂P, Tendsto (fun n => A n w) atTop (𝓝 a))
    (cb : ∀ᵐ w ∂P, Tendsto (fun n => B n w) atTop (𝓝 b))
    (cc : ∀ᵐ w ∂P, Tendsto (fun n => C n w) atTop (𝓝 (a-b)))
    (V W : ℕ → Ω → ℝ) (mV : ∀ n, AEMeasurable (V n) P)
    (mW : ∀ n, AEMeasurable (W n) P) (v u : ℝ)
    (expansion : ∀ᵐ w ∂P, ∀ᶠ n in atTop,
      V n w-v = A n w ⬝ᵥ totals X Z n w ∧ W n w-u = B n w ⬝ᵥ totals X Z n w)
    (pos : 0 < Var[fun w => value Z (a-b) (X 0 w);P]) :
    TendstoInDistribution (fun (n : ℕ) w =>
      Real.sqrt n*((V n w-W n w)-(v-u))/Real.sqrt (second X Z C n w))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have lim : ∀ᵐ w ∂P, Tendsto (fun n => A n w - B n w) atTop (𝓝 (a-b)) := by
    filter_upwards [ca,cb] with w x y
    exact x.sub y
  have zero : (a-b) ⬝ᵥ (0 : J → ℝ) = 0 := by simp
  have clt := numerator h (B := fun n w => A n w - B n w)
    (fun n => (ma n).sub (mb n)) lim zero (by simp)
  have std := Ratio.student clt HasLaw.id (secondMeas h mc) (varianceLimit h cc zero) pos
  refine Ratio.transfer std (fun n => ?_) ?_
  · exact (aemeasurable_const.mul (((mV n).sub (mW n)).sub aemeasurable_const)).div
      (secondMeas h mc n).sqrt
  filter_upwards [expansion] with w hw
  filter_upwards [hw] with n hn
  rw [sub_dotProduct,← hn.1,← hn.2]
  ring

/-- The sample denominator replaces the population denominator
    in the exact expansion of each ratio. -/
theorem ratio (r R d D : ℝ) (hd : d ≠ 0) (hD : D ≠ 0) :
    R/D-r/d = ((R-r) - (r/d)*(D-d))/D := by field_simp;ring

/-- Pooled cell mean. r is the treated outcome-change total, d the
    exposed cell mass and c the control outcome-change mean. -/
theorem pooled (r R d D c C : J → ℝ) (m : ℝ)
    (rank : ∑ j, D j ≠ 0)
    (target : ∑ j, (r j-d j*c j) = m * ∑ j, d j) :
    (∑ j, (R j-D j*C j))/(∑ j, D j) - m =
      (∑ j, (R j-r j-(D j-d j)*(c j+m)-D j*(C j-c j)))/(∑ j, D j) := by
  rw [div_sub' rank]
  have eq (j) : R j-r j-(D j-d j)*(c j+m)-D j*(C j-c j) =
      (R j-D j*C j) - (r j-d j*c j) - D j*m + d j*m := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← sum_mul]
  rw [sum_sub_distrib] at target
  rw [target]
  ring

end
end TopicsSampling.Cohort
