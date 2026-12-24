module
public import TopicsSampling.EntropyRows

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Matrix RealInnerProductSpace
open scoped Topology
namespace TopicsSampling.Entropy

variable {G S Ω : Type*} [Fintype G] [Nonempty G] [DecidableEq G]
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → S} (L : Submodule ℝ (G → ℝ)) (H K : S → Mass G) (r m : Mass G)

noncomputable def multiplier (q : Mass G) :=
  ((fun j => Real.exp (fit L q j)),(share q)⁻¹)

noncomputable def applyWeight (z : Vec G × ((G → ℝ) × ℝ)) :=
  (z.1 none - ∑ j, z.2.1 j * z.1 (some j)) * z.2.2

omit [Nonempty G] [DecidableEq G] in
theorem meas : Measurable (multiplier L) := by
  unfold multiplier share
  have := measurableFit L
  fun_prop

omit [DecidableEq G] in
theorem fixed (pos : Positive r) (hp : logit r ∈ L) :
    ContinuousAt (multiplier L) r ∧
    multiplier L r = ((fun j => r j true/r j false),(share r)⁻¹) := by
  constructor
  · have c := continuousFit L pos
    have z := (sharePos pos).ne'
    unfold multiplier
    have h : Continuous (share (G := G)) := by unfold share; fun_prop
    exact (continuousAt_pi.mpr fun j =>
      Real.continuous_exp.continuousAt.comp (continuousAt_pi.mp c j)).prodMk_nhds
        (h.continuousAt.inv₀ z)
  · unfold multiplier
    simp_rw [correct L pos hp]

set_option maxHeartbeats 1000000 in
/-- At the intersection the weighted residuals use random coefficients
    converging to the canonical gradient multipliers. H contains the
    stratum-arm indicators, K the indicator times the observed outcome. -/
theorem limit (pos : Positive r) (hp : logit r ∈ L) (hy : (fun j => m j false) ∈ L)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (mh : ∀ j d, Measurable (fun s => H s j d))
    (mk : ∀ j d, Measurable (fun s => K s j d))
    (ih : ∀ j d, Integrable (fun ω => H (X 0 ω) j d) P)
    (ik : ∀ j d, Integrable (fun ω => K (X 0 ω) j d) P)
    (eh : ∀ j d, ∫ ω, H (X 0 ω) j d ∂P = r j d)
    (ek : ∀ j d, ∫ ω, K (X 0 ω) j d ∂P = r j d*m j d)
    (moment : MemLp (row H K r m ∘ X 0) 2 P)
    (C : Matrix (Option G) (Option G) ℝ) (psd : C.PosSemidef)
    (covar : ∀ t : Vec G, Var[fun ω => ⟪row H K r m (X 0 ω),t⟫; P] = t ⬝ᵥ C *ᵥ t) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt n * (estimate L (table X H n ω) (table X K n ω) - target r m))
      atTop (fun z : Vec G => project z (fun j => r j true/r j false) (share r))
      (fun _ => P) (multivariateGaussian 0 C) := by
  have mr : Measurable (row H K r m) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Option G => ℝ)).measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | none => exact Finset.measurable_fun_sum univ fun j _ =>
        (mk j true).sub (measurable_const.mul (mh j true))
    | some j => exact (mk j false).sub (measurable_const.mul (mh j false))
  have clt := EconometricsGuide.ScoreCLT.iidScore P (fun i => row H K r m ∘ X i)
    moment (centered X H K r m pos ih ik eh ek (moment.integrable (by norm_num)))
    (ind.comp _ (fun _ => mr)) (fun i => (ident i).comp mr) C psd covar
  have ev : ∀ᵐ ω ∂P, Tendsto (fun n => table X H n ω) atTop (𝓝 r) := by
    have a : ∀ᵐ ω ∂P, ∀ j d, Tendsto (fun n => table X H n ω j d) atTop (𝓝 (r j d)) := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun d => ?_
      rw [← eh]
      exact Ratio.average ind ident (mh j d) (ih j d)
    filter_upwards [a] with ω h
    exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr (h j)
  let W := fun n => multiplier L ∘ table X H n
  have mw (n) : AEMeasurable (W n) P :=
    (meas L).comp_aemeasurable (tableMeas X H ident mh n)
  have hw : TendstoInMeasure P W atTop (fun _ => multiplier L r) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (mw n).aestronglyMeasurable)
    filter_upwards [ev] with ω h
    exact (fixed L r pos hp).1.tendsto.comp h
  have joint := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := applyWeight) (by unfold applyWeight; fun_prop) hw mw
  rw [(fixed L r pos hp).2] at joint
  unfold project
  simp_rw [div_eq_mul_inv]
  refine Ratio.transfer joint (fun n => ?_) ?_
  · have a := tableMeas X H ident mh n
    have b := tableMeas X K ident mk n
    have c := (measurableFit L).comp_aemeasurable a
    unfold estimate share
    apply AEMeasurable.const_mul
    apply AEMeasurable.sub _ aemeasurable_const
    apply AEMeasurable.div
    · apply Finset.aemeasurable_fun_sum
      intro j _
      have bk := aemeasurable_pi_iff.mp (aemeasurable_pi_iff.mp b j)
      exact (bk true).sub ((Real.continuous_exp.measurable.comp_aemeasurable
        (aemeasurable_pi_iff.mp c j)).mul (bk false))
    exact Finset.aemeasurable_fun_sum univ fun j _ =>
      aemeasurable_pi_iff.mp (aemeasurable_pi_iff.mp a j) true
  filter_upwards [ev] with ω h
  filter_upwards [interior h pos] with n hn
  simp only [Function.comp_apply]
  rw [expansion L _ _ _ _ hn hy,← scaled X H K r m n ω]
  simp only [W,Function.comp_apply,applyWeight,multiplier,PiLp.smul_apply,smul_eq_mul,
    project,div_eq_mul_inv]
  rw [← mul_assoc,mul_sub,Finset.mul_sum]
  simp_rw [mul_left_comm (Real.sqrt n) (Real.exp _)]

omit [MeasurableSpace S] [Nonempty G] [IsProbabilityMeasure P] in
/-- The projected normal in limit has exactly the variance of the
    observed-data derivative in the unrestricted finite law. -/
theorem efficient (C : Matrix (Option G) (Option G) ℝ) (psd : C.PosSemidef)
    (covar : ∀ t : Vec G, Var[fun ω => ⟪row H K r m (X 0 ω),t⟫; P] = t ⬝ᵥ C *ᵥ t) :
    HasLaw (fun z : Vec G => project z (fun j => r j true/r j false) (share r))
      (gaussianReal 0 (Var[fun ω => derivative r m (H (X 0 ω)) (K (X 0 ω)); P]).toNNReal)
      (multivariateGaussian 0 C) := by
  let Q := multivariateGaussian (0 : Vec G) C
  let W : Vec G →L[ℝ] ℝ := {
    toFun := fun z => project z (fun j => r j true/r j false) (share r)
    map_add' := by
      intro u v
      simp only [project,PiLp.add_apply,mul_add,sum_add_distrib]
      ring
    map_smul' := by
      intro c v
      simp only [project,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,
        mul_left_comm _ c,← mul_sum]
      ring
    cont := by unfold project; fun_prop }
  let t := (InnerProductSpace.toDual ℝ (Vec G)).symm W
  have tv (z : Vec G) : ⟪t,z⟫ = W z := InnerProductSpace.toDual_symm_apply
  have gauss := IsGaussian.map_eq_gaussianReal (μ := Q) (innerSL ℝ t)
  have mean : ∫ z, (innerSL ℝ t) z ∂Q = 0 := by
    rw [(innerSL ℝ t).integral_comp_id_comm IsGaussian.integrable_id]
    simp [Q]
  have v : Var[⇑(innerSL ℝ t); Q] =
      Var[fun ω => derivative r m (H (X 0 ω)) (K (X 0 ω)); P] := by
    change Var[fun z => ⟪t,z⟫; Q] = _
    rw [← covariance_self, ← covarianceBilin_apply_eq_cov,
      covarianceBilin_multivariateGaussian psd,← covar]
    · have e (ω) : ⟪row H K r m (X 0 ω),t⟫ =
          derivative r m (H (X 0 ω)) (K (X 0 ω)) := by
        rw [real_inner_comm,tv]
        exact influence _ _ _ _
      simp_rw [e]
    · exact IsGaussian.memLp_two_id
    · fun_prop
  rw [mean,v] at gauss
  change HasLaw (fun z => W z) _ Q
  refine ⟨by fun_prop,?_⟩
  rw [show (fun z => W z) = ⇑(innerSL ℝ t) from funext fun w => (tv w).symm]
  exact gauss

end TopicsSampling.Entropy
