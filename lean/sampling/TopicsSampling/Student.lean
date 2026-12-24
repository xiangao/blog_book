module
public import TopicsSampling.HC1

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TopicsSampling.Ratio
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure T} [IsProbabilityMeasure Q]

theorem changeLaw {A : ℕ → Ω → ℝ} {Z : T → ℝ} {R : Measure ℝ} [IsProbabilityMeasure R]
    (clt : TendstoInDistribution A atTop Z (fun _ => P) Q)
    (law : HasLaw Z R Q) :
    TendstoInDistribution A atTop id (fun _ => P) R := by
  refine ⟨clt.forall_aemeasurable,aemeasurable_id,?_⟩
  convert! clt.tendsto using 2
  apply congrArg nhds
  apply ProbabilityMeasure.toMeasure_injective
  exact (Measure.map_id (μ := R)).trans law.map_eq.symm

/-- No independence between the estimated variance and the numerator is needed. -/
theorem student {A V : ℕ → Ω → ℝ} {Z : T → ℝ} {q : ℝ}
    (clt : TendstoInDistribution A atTop Z (fun _ => P) Q)
    (normal : HasLaw Z (gaussianReal 0 q.toNNReal) Q)
    (meas : ∀ n, AEMeasurable (V n) P)
    (cons : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 q)) (pos : 0 < q) :
    TendstoInDistribution (fun n ω => A n ω / Real.sqrt (V n ω))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  let R := fun n ω => (Real.sqrt (V n ω))⁻¹
  have mr : ∀ n, AEMeasurable (R n) P := fun n => (meas n).sqrt.inv
  have cr : TendstoInMeasure P R atTop (fun _ => (Real.sqrt q)⁻¹) := by
    apply tendstoInMeasure_of_tendsto_ae (fun i => (mr i).aestronglyMeasurable)
    filter_upwards [cons] with ω h
    exact h.sqrt.inv₀ (by positivity)
  have joint := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop) cr mr
  have std := gaussianReal_div_const normal (Real.sqrt q)
  have eq : NNReal.mk (Real.sqrt q ^ 2) (sq_nonneg _) = q.toNNReal := by
    ext
    simp [Real.sq_sqrt pos.le, Real.toNNReal_of_nonneg pos.le]
  rw [zero_div,eq,div_self (by positivity : q.toNNReal ≠ 0)] at std
  simp only [div_eq_mul_inv] at std ⊢
  exact changeLaw joint std

theorem adjustment (k : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) / (n-k)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := k)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub h).inv₀ (by simp)
  rw [sub_zero,inv_one] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : 1 - k / (n:ℝ) = (n-k)/n := by
    rw [sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]
  rw [e,inv_div]

end TopicsSampling.Ratio
