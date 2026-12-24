module
public import TopicsSampling.GridVariance
public import TopicsSampling.Small
public import TopicsSampling.Student

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TopicsSampling.Wage
noncomputable section
variable {Ω S J : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype J]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
  {Z : J → S → ℝ} {B : ℕ → Ω → J → ℝ} {b d μ : J → ℝ}

/-- In each stratum we keep counts and outcome totals for both arms.
    The fit changes the coefficients applied to these sufficient statistics. -/
def value (Z : J → S → ℝ) (b : J → ℝ) (s : S) := ∑ j, b j * Z j s
def totals (X : ℕ → Ω → S) (Z : J → S → ℝ) (n : ℕ) (ω : Ω) :=
  fun j => Ratio.avg X (Z j) n ω

structure Sample (P : Measure Ω) (X : ℕ → Ω → S) (Z : J → S → ℝ) (μ : J → ℝ) : Prop where
  ind : iIndepFun X P
  idn : ∀ i, IdentDistrib (X i) (X 0) P P
  meas : ∀ j, Measurable (Z j)
  mom : ∀ j, MemLp (fun ω => Z j (X 0 ω)) 2 P
  mean : ∀ j, ∫ ω, Z j (X 0 ω) ∂P = μ j

variable (h : Sample P X Z μ)
include h

omit [IsProbabilityMeasure P] in
theorem totalsMeas (n : ℕ) : AEMeasurable (totals X Z n) P :=
  aemeasurable_pi_iff.mpr fun j => Ratio.avgMeas h.idn (h.meas j) n

theorem totalsLaw : ∀ᵐ ω ∂P, Tendsto (fun n => totals X Z n ω) atTop (𝓝 μ) := by
  have law : ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n => totals X Z n ω j) atTop (𝓝 (μ j)) := by
    refine ae_all_iff.mpr fun j => ?_
    rw [← h.mean j]
    exact Ratio.average h.ind h.idn (h.meas j) ((h.mom j).integrable (by norm_num))
  filter_upwards [law] with ω l
  exact tendsto_pi_nhds.mpr l

omit [IsProbabilityMeasure P] in
theorem valueMeas (b : J → ℝ) : Measurable (value Z b) :=
  Finset.measurable_fun_sum univ fun j _ => measurable_const.mul (h.meas j)

omit [IsProbabilityMeasure P] in
theorem moment (b : J → ℝ) : MemLp (fun ω => value Z b (X 0 ω)) 2 P :=
  memLp_finsetSum univ fun j _ => (h.mom j).const_mul (b j)

theorem mean (b : J → ℝ) : (∫ ω, value Z b (X 0 ω) ∂P) = b ⬝ᵥ μ := by
  unfold value
  rw [integral_finsetSum _ fun j _ => ((h.mom j).integrable (by norm_num)).const_mul _]
  simp_rw [integral_const_mul,h.mean]
  rfl

omit h [MeasurableSpace Ω] [MeasurableSpace S] in
theorem sampleMean (X : ℕ → Ω → S) (Z : J → S → ℝ) (b : J → ℝ) (n : ℕ) (ω : Ω) :
    Ratio.avg X (value Z b) n ω = b ⬝ᵥ totals X Z n ω := by
  simp only [value,Ratio.avg,dotProduct,totals]
  rw [sum_comm]
  simp only [← mul_sum,sum_div,mul_div_assoc]

omit h in
theorem smallSum (A : J → ℕ → Ω → ℝ)
    (m : ∀ j n, AEMeasurable (A j n) P) (l : ∀ j, TendstoInMeasure P (A j) atTop 0) :
    TendstoInMeasure P (fun n ω => ∑ j, A j n ω) atTop 0 := by
  suffices ∀ s : Finset J, TendstoInMeasure P (fun n ω => ∑ j ∈ s, A j n ω) atTop 0 from this _
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact Delta.addSmall (m i) (fun n => Finset.aemeasurable_fun_sum s fun j _ => m j n) (l i) ih

/-- The estimated multiplier need not be independent of the rows. -/
theorem empirical (mb : ∀ n, AEMeasurable (B n) P)
    (cb : ∀ᵐ ω ∂P, Tendsto (fun n => B n ω) atTop (𝓝 b)) :
    TendstoInMeasure P (fun (n : ℕ) ω => ∑ j, (Real.sqrt n * (totals X Z n ω j - μ j)) *
      (B n ω j - b j)) atTop 0 := by
  apply smallSum
  · exact fun j n => (aemeasurable_const.mul ((Ratio.avgMeas h.idn (h.meas j) n).sub
      aemeasurable_const)).mul ((aemeasurable_pi_iff.mp (mb n) j).sub aemeasurable_const)
  intro j
  have clt := Logit.meanLimit h.ind h.idn (h.meas j) (h.mom j)
  rw [h.mean j] at clt
  have m (n) := (aemeasurable_pi_iff.mp (mb n) j).sub (aemeasurable_const (b := b j))
  have l : TendstoInMeasure P (fun n ω => B n ω j - b j) atTop (fun _ => (0:ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (m n).aestronglyMeasurable)
    filter_upwards [cb] with ω c
    simpa using (tendsto_pi_nhds.mp c j).sub_const (b j)
  have v := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.1*x.2) (by fun_prop) l m
  simp only [mul_zero] at v
  exact Delta.negligible v

end
end TopicsSampling.Wage
