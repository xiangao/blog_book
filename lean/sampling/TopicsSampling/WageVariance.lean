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


def second (X : ℕ → Ω → S) (Z : J → S → ℝ) (B : ℕ → Ω → J → ℝ)
    (n : ℕ) (ω : Ω) := Ratio.avg X (fun s => (value Z (B n ω) s)^2) n ω

omit [MeasurableSpace S] in
theorem square (Z : J → S → ℝ) (b : J → ℝ) (s : S) :
    (value Z b s)^2 = ∑ j, ∑ k, (b j*b k)*(Z j s*Z k s) := by
  rw [value,pow_two,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

omit [MeasurableSpace Ω] [MeasurableSpace S] in
theorem cross (X : ℕ → Ω → S) (Z : J → S → ℝ) (B : ℕ → Ω → J → ℝ) (n : ℕ) (ω : Ω) :
    second X Z B n ω =
      ∑ j, ∑ k, (B n ω j*B n ω k)*Ratio.avg X (fun s => Z j s*Z k s) n ω := by
  unfold second Ratio.avg
  simp_rw [square]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,sum_div]
  simp_rw [← mul_sum,mul_div_assoc]

variable (h : Sample P X Z μ)
include h

omit [IsProbabilityMeasure P] in
theorem secondMeas (mb : ∀ n, AEMeasurable (B n) P) (n : ℕ) :
    AEMeasurable (second X Z B n) P := by
  rw [funext (cross X Z B n)]
  exact Finset.aemeasurable_fun_sum univ fun j _ =>
    Finset.aemeasurable_fun_sum univ fun k _ =>
    ((aemeasurable_pi_iff.mp (mb n) j).mul (aemeasurable_pi_iff.mp (mb n) k)).mul
      (Ratio.avgMeas h.idn ((h.meas j).mul (h.meas k)) n)

theorem variance (zero : b ⬝ᵥ μ = 0) :
    Var[fun ω => value Z b (X 0 ω); P] =
      ∑ j, ∑ k, (b j*b k)*∫ ω, Z j (X 0 ω)*Z k (X 0 ω) ∂P := by
  rw [variance_eq_integral (moment h b).aemeasurable,mean h b,zero]
  simp_rw [sub_zero,square]
  have i (j k : J) : Integrable (fun ω => (b j*b k)*(Z j (X 0 ω)*Z k (X 0 ω))) P := ((h.mom j).integrable_mul (h.mom k)).const_mul (b j*b k)
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i j k]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => i j k]
  simp_rw [integral_const_mul]

theorem varianceLimit (cb : ∀ᵐ ω ∂P, Tendsto (fun n => B n ω) atTop (𝓝 b))
    (zero : b ⬝ᵥ μ = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => second X Z B n ω) atTop
      (𝓝 Var[fun ω => value Z b (X 0 ω); P]) := by
  have ll : ∀ᵐ ω ∂P, ∀ j k, Tendsto (fun n =>
      Ratio.avg X (fun s => Z j s * Z k s) n ω) atTop
      (𝓝 (∫ ω, Z j (X 0 ω)*Z k (X 0 ω) ∂P)) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
      Ratio.average h.ind h.idn ((h.meas j).mul (h.meas k)) ((h.mom j).integrable_mul (h.mom k))
  filter_upwards [ll,cb] with ω law c
  simp_rw [cross,variance h zero]
  exact tendsto_finsetSum univ fun j _ => tendsto_finsetSum univ fun k _ =>
    ((tendsto_pi_nhds.mp c j).mul (tendsto_pi_nhds.mp c k)).mul (law j k)

end
end TopicsSampling.Wage
