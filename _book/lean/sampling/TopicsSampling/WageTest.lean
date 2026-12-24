module
public import TopicsSampling.WageLimit
public import TopicsSampling.WageVariance

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TopicsSampling.Wage
noncomputable section
variable {Ω S J : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype J]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
  {Z : J → S → ℝ} {B : ℕ → Ω → J → ℝ} {b d μ : J → ℝ}


def residual (X : ℕ → Ω → S) (Z : J → S → ℝ) (B : ℕ → Ω → J → ℝ)
    (d : J → ℝ) (n : ℕ) (ω : Ω) :=
  B n ω - (fitted X Z B d n ω) • d

/-- On the numerator scale, use n-1 because the fitted residuals sum to zero. -/
def vhat (X : ℕ → Ω → S) (Z : J → S → ℝ) (B : ℕ → Ω → J → ℝ)
    (d : J → ℝ) (n : ℕ) (ω : Ω) :=
  ((n:ℝ)/(n-1)) * second X Z (residual X Z B d) n ω

def test (X : ℕ → Ω → S) (Z : J → S → ℝ) (B : ℕ → Ω → J → ℝ)
    (d : J → ℝ) (τ : ℝ) (n : ℕ) (ω : Ω) :=
  Real.sqrt n * (fitted X Z B d n ω - τ) * (d ⬝ᵥ totals X Z n ω) /
    Real.sqrt (vhat X Z B d n ω)

omit [MeasurableSpace Ω] [MeasurableSpace S] in
theorem centered (X : ℕ → Ω → S) (Z : J → S → ℝ) (B : ℕ → Ω → J → ℝ)
    (d : J → ℝ) (n : ℕ) (ω : Ω) (pos : 0 < d ⬝ᵥ totals X Z n ω) :
    Ratio.avg X (value Z (residual X Z B d n ω)) n ω = 0 := by
  rw [sampleMean,residual,sub_dotProduct,smul_dotProduct,smul_eq_mul,fitted,
    div_mul_cancel₀ _ pos.ne',sub_self]

theorem scaled (t τ r v n : ℝ) :
    Real.sqrt n * (t-τ) * r / Real.sqrt v =
      (t-τ) / ((Real.sqrt v / r) / Real.sqrt n) := by
  rw [div_div_eq_mul_div,div_div_eq_mul_div]
  ring

set_option maxHeartbeats 1200000 in
theorem student (h : Sample P X Z μ) (mb : ∀ n, AEMeasurable (B n) P)
    (cb : ∀ᵐ ω ∂P, Tendsto (fun n => B n ω) atTop (𝓝 b))
    (pos : 0 < d ⬝ᵥ μ) {τ : ℝ} (target : b ⬝ᵥ μ = τ * (d ⬝ᵥ μ))
    (rate : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.sqrt n * ((B n ω - τ • d) ⬝ᵥ μ)) atTop (𝓝 0))
    (pv : 0 < Var[fun ω => value Z (b - τ • d) (X 0 ω); P]) :
    TendstoInDistribution (test X Z B d τ) atTop id (fun _ => P) (gaussianReal 0 1) := by
  have z : (b-τ • d) ⬝ᵥ μ = 0 := by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,target,sub_self]
  have c : ∀ᵐ ω ∂P, Tendsto (fun n => B n ω - τ • d) atTop (𝓝 (b - τ • d)) := by
    filter_upwards [cb] with ω e
    exact e.sub_const _
  have clt := numerator h (B := fun n ω => B n ω - τ • d)
    (fun n => (mb n).sub aemeasurable_const) c z rate
  have mr (n) : AEMeasurable (residual X Z B d n) P :=
    (mb n).sub ((fittedMeas h d mb n).smul aemeasurable_const)
  have cr : ∀ᵐ ω ∂P, Tendsto (fun n => residual X Z B d n ω) atTop (𝓝 (b-τ • d)) := by
    filter_upwards [cb,consistent h cb pos target] with ω l a
    exact l.sub (a.smul tendsto_const_nhds)
  have mv (n) : AEMeasurable (vhat X Z B d n) P :=
    aemeasurable_const.mul (secondMeas h mr n)
  have cv : ∀ᵐ ω ∂P, Tendsto (fun n => vhat X Z B d n ω) atTop
      (𝓝 Var[fun ω => value Z (b-τ • d) (X 0 ω); P]) := by
    filter_upwards [varianceLimit h cr z] with ω l
    simpa only [vhat,one_mul] using (Ratio.adjustment 1).mul l
  have std := Ratio.student clt HasLaw.id mv cv pv
  refine Ratio.transfer std (fun n => ?_) ?_
  · have md : AEMeasurable (fun ω => d ⬝ᵥ totals X Z n ω) P :=
      Finset.aemeasurable_fun_sum univ fun j _ => aemeasurable_const.mul
        (aemeasurable_pi_iff.mp (totalsMeas h n) j)
    exact ((aemeasurable_const.mul ((fittedMeas h d mb n).sub aemeasurable_const)).mul md).div
      (mv n).sqrt
  filter_upwards [totalsLaw h] with ω l
  filter_upwards [(dot (tendsto_const_nhds (x := d)) l).eventually_const_lt pos] with n hn
  dsimp only [test]
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_assoc,sub_mul,fitted,
    div_mul_cancel₀ _ hn.ne']

end
end TopicsSampling.Wage
