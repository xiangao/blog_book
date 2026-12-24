module
public import TopicsSampling.WageBasis

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TopicsSampling.Wage
noncomputable section
variable {Ω S J : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype J]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
  {Z : J → S → ℝ} {B : ℕ → Ω → J → ℝ} {b d μ : J → ℝ}


def fitted (X : ℕ → Ω → S) (Z : J → S → ℝ) (B : ℕ → Ω → J → ℝ)
    (d : J → ℝ) (n : ℕ) (ω : Ω) :=
  (B n ω ⬝ᵥ totals X Z n ω) / (d ⬝ᵥ totals X Z n ω)

variable (h : Sample P X Z μ)
include h

omit [IsProbabilityMeasure P] in
theorem fittedMeas (d : J → ℝ) (mb : ∀ n, AEMeasurable (B n) P) (n : ℕ) :
    AEMeasurable (fitted X Z B d n) P := by
  have m := totalsMeas h n
  unfold fitted dotProduct
  exact (Finset.aemeasurable_fun_sum univ fun j _ => (aemeasurable_pi_iff.mp (mb n) j).mul
    (aemeasurable_pi_iff.mp m j)).div (Finset.aemeasurable_fun_sum univ fun j _ =>
    aemeasurable_const.mul (aemeasurable_pi_iff.mp m j))

omit h in
theorem dot {a z : ℕ → J → ℝ} {v w : J → ℝ}
    (x : Tendsto a atTop (𝓝 v)) (y : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n => a n ⬝ᵥ z n) atTop (𝓝 (v ⬝ᵥ w)) :=
  tendsto_finsetSum univ fun j _ => (tendsto_pi_nhds.mp x j).mul (tendsto_pi_nhds.mp y j)

theorem consistent (cb : ∀ᵐ ω ∂P, Tendsto (fun n => B n ω) atTop (𝓝 b))
    (pos : 0 < d ⬝ᵥ μ) {τ : ℝ} (target : b ⬝ᵥ μ = τ * (d ⬝ᵥ μ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => fitted X Z B d n ω) atTop (𝓝 τ) := by
  filter_upwards [cb,totalsLaw h] with ω c z
  have l := (dot c z).div (dot (tendsto_const_nhds (x := d)) z) pos.ne'
  rw [target,mul_div_cancel_right₀ _ pos.ne'] at l
  exact l

set_option maxHeartbeats 800000 in
/-- The random numerator coefficients here include minus the target
    times the denominator coefficients. Their population drift must
    vanish on the root-n scale. No independence of fitted weights. -/
theorem numerator (mb : ∀ n, AEMeasurable (B n) P)
    (cb : ∀ᵐ ω ∂P, Tendsto (fun n => B n ω) atTop (𝓝 b))
    (zero : b ⬝ᵥ μ = 0)
    (rate : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.sqrt n * (B n ω ⬝ᵥ μ)) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (B n ω ⬝ᵥ totals X Z n ω))
      atTop id (fun _ => P) (gaussianReal 0 (Var[fun ω => value Z b (X 0 ω); P]).toNNReal) := by
  have clt := Logit.meanLimit h.ind h.idn (valueMeas h b) (moment h b)
  rw [mean h b,zero] at clt
  simp only [sub_zero,sampleMean] at clt
  have m (n) : AEMeasurable (fun ω => Real.sqrt (n:ℕ) * (B n ω ⬝ᵥ μ)) P := by
    unfold dotProduct
    exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum univ fun j _ =>
      (aemeasurable_pi_iff.mp (mb n) j).mul aemeasurable_const)
  have mm (n : ℕ) : AEMeasurable (fun ω => ∑ j, (Real.sqrt n * (totals X Z n ω j - μ j)) *
      (B n ω j - b j)) P :=
    Finset.aemeasurable_fun_sum univ fun j _ =>
      (aemeasurable_const.mul ((Ratio.avgMeas h.idn (h.meas j) n).sub aemeasurable_const)).mul
        ((aemeasurable_pi_iff.mp (mb n) j).sub aemeasurable_const)
  have drift : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * (B n ω ⬝ᵥ μ)) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n => (m n).aestronglyMeasurable) rate
  have small := Delta.addSmall mm m (empirical h mb cb) drift
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ clt ?_ ?_
  · convert! small using 1
    funext n ω
    dsimp only [Pi.add_apply,Pi.sub_apply]
    have e : (∑ j, (Real.sqrt n * (totals X Z n ω j - μ j)) * (B n ω j - b j)) =
        Real.sqrt n * ((B n ω-b) ⬝ᵥ (totals X Z n ω-μ)) := by
      rw [dotProduct,mul_sum]
      exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [e,sub_dotProduct,dotProduct_sub,dotProduct_sub,zero]
    ring
  · intro n
    unfold dotProduct
    exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum univ fun j _ =>
      (aemeasurable_pi_iff.mp (mb n) j).mul (aemeasurable_pi_iff.mp (totalsMeas h n) j))

end
end TopicsSampling.Wage
