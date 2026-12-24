module
public import TopicsSampling.Ratio

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.Ratio
variable {Ω S G : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Fintype G] [DecidableEq G] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}

noncomputable def score (u d : G → S → ℝ) (p m : G → ℝ) (s : S) :
    EuclideanSpace ℝ G :=
  WithLp.toLp 2 (fun j => influence (u j) (d j) (p j) (m j) s)

set_option maxHeartbeats 1000000 in
/-- CLT for an arbitrary contrast of finitely many ratios, including
    the signed four-cell interaction with random positive cell shares. -/
theorem contrast (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {u d : G → S → ℝ} {p m : G → ℝ} (v : G → ℝ)
    (hu : ∀ j, Measurable (u j)) (hd : ∀ j, Measurable (d j))
    (iu : ∀ j, Integrable (u j ∘ X 0) P) (idn : ∀ j, Integrable (d j ∘ X 0) P)
    (pos : ∀ j, 0 < p j) (mass : ∀ j, ∫ ω, d j (X 0 ω) ∂P = p j)
    (target : ∀ j, ∫ ω, u j (X 0 ω) ∂P = p j * m j)
    (moment : MemLp (score u d p m ∘ X 0) 2 P)
    (C : Matrix G G ℝ) (psd : C.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ G,
      Var[fun ω => ⟪score u d p m (X 0 ω),t⟫; P] = t ⬝ᵥ C *ᵥ t) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt n * ∑ j, v j * (fit X (u j) (d j) n ω - m j))
      atTop (fun z : EuclideanSpace ℝ G => ∑ j, v j * z j)
      (fun _ => P) (multivariateGaussian 0 C) := by
  have hs : Measurable (score u d p m) := by
    apply (PiLp.continuous_toLp 2 (fun _ : G => ℝ)).measurable.comp
    exact measurable_pi_iff.mpr fun j =>
      ((hu j).sub (measurable_const.mul (hd j))).div measurable_const
  have hz : ∫ ω, (score u d p m ∘ X 0) ω ∂P = 0 := by
    ext j
    let L : EuclideanSpace ℝ G →L[ℝ] ℝ := PiLp.proj 2 (fun _ : G => ℝ) j
    change L (∫ ω, (score u d p m ∘ X 0) ω ∂P) = 0
    rw [← L.integral_comp_comm (moment.integrable (by norm_num))]
    exact centered (iu j) (idn j) (mass j) (target j)
  have clt := EconometricsGuide.ScoreCLT.iidScore P (fun i => score u d p m ∘ X i)
    moment hz (ind.comp _ (fun _ => hs)) (fun i => (ident i).comp hs) C psd covar
  have conv : ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n => avg X (d j) n ω) atTop (𝓝 (p j)) := by
    apply ae_all_iff.mpr
    intro j
    rw [← mass j]
    exact average ind ident (hd j) (idn j)
  let W := fun n ω j => p j / avg X (d j) n ω
  have hW : ∀ n, AEMeasurable (W n) P := fun n => aemeasurable_pi_iff.mpr
    fun j => aemeasurable_const.div (avgMeas ident (hd j) n)
  have hw : TendstoInMeasure P W atTop (fun _ => 1) := by
    apply tendstoInMeasure_of_tendsto_ae (fun i => (hW i).aestronglyMeasurable)
    filter_upwards [conv] with ω h
    apply tendsto_pi_nhds.mpr
    intro j
    have h' := (tendsto_const_nhds (x := p j)).div (h j) (pos j).ne'
    rw [div_self (pos j).ne'] at h'
    exact h'
  have joint := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : EuclideanSpace ℝ G × (G → ℝ) => ∑ j, v j * (z.1 j * z.2 j))
    (by fun_prop) hw hW
  simp only [id_eq, Pi.one_apply, mul_one] at joint
  refine transfer joint (fun n => aemeasurable_const.mul
    (Finset.aemeasurable_fun_sum univ fun j _ => aemeasurable_const.mul
      (((avgMeas ident (hu j) n).div (avgMeas ident (hd j) n)).sub aemeasurable_const))) ?_
  filter_upwards [conv] with ω h
  have ev : ∀ᶠ n in atTop, ∀ j, avg X (d j) n ω ≠ 0 :=
    Filter.eventually_all.mpr fun j => (h j).eventually_ne (pos j).ne'
  filter_upwards [eventually_gt_atTop 0,ev] with n hn hne
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm, linearization X (u j) (d j) (p j) (m j) n ω (pos j).ne' hn (hne j)]
  let L : EuclideanSpace ℝ G →L[ℝ] ℝ := PiLp.proj 2 (fun _ : G => ℝ) j
  have proj := map_sum L (fun i => (score u d p m ∘ X i) ω) (range n)
  rw [PiLp.smul_apply, smul_eq_mul]
  exact congrArg (fun x => v j * ((Real.sqrt n)⁻¹ * x * W n ω j)) proj.symm

end TopicsSampling.Ratio
