module
public import TopicsSampling.SampleFit

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset RealInnerProductSpace
open scoped Topology

namespace TopicsSampling.Logit

theorem measurableInverse {R : Type*} [NormedRing R] [CompleteSpace R]
    [MeasurableSpace R] [BorelSpace R] : Measurable (Ring.inverse : R → R) := by
  apply measurable_of_restrict_of_restrict_compl Units.isOpen.measurableSet
  · apply Continuous.measurable
    apply continuousOn_iff_continuous_domRestrict.mp
    rintro _ ⟨u,rfl⟩
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  · have eq : {x : R | IsUnit x}ᶜ.domRestrict Ring.inverse = fun _ => (0:R) := by
      funext x
      exact Ring.inverse_non_unit x.1 x.2
    rw [eq]
    exact measurable_const

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E × ℝ} {a : ℕ → Ω → E} {b : E}

noncomputable def curv (X : ℕ → Ω → E × ℝ) (u v : ℕ → Ω → E) (n : ℕ) (ω : Ω) :=
  curvatureAvg (fun i => X i ω) n (u n ω) (v n ω)

noncomputable def invInfo (X : ℕ → Ω → E × ℝ) (a : ℕ → Ω → E) (n : ℕ) (ω : Ω) :=
  Ring.inverse (curv X a a n ω)

omit [IsProbabilityMeasure P] in
theorem curvMeas (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {u v : ℕ → Ω → E} (mu : ∀ n, AEMeasurable (u n) P)
    (mv : ∀ n, AEMeasurable (v n) P) (n : ℕ) : AEMeasurable (curv X u v n) P := by
  have row (i : ℕ) : AEMeasurable (fun ω => secant (X i ω) (u n ω) (v n ω)) P := by
    have h : AEMeasurable (fun ω => (X i ω,u n ω,v n ω)) P :=
      (ident i).aemeasurable_fst.prodMk ((mu n).prodMk (mv n))
    have f : Continuous (fun z : (E × ℝ) × E × E => secant z.1 z.2.1 z.2.2) :=
      secantContinuous
    have m := f.measurable.comp_aemeasurable h
    simp only [Function.comp_def] at m
    exact m
  have s := Finset.aemeasurable_fun_sum (range n) (fun i _ => row i)
  exact s.const_smul ((n:ℝ)⁻¹)

omit [IsProbabilityMeasure P] in
theorem invMeas (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (ma : ∀ n, AEMeasurable (a n) P) (n : ℕ) : AEMeasurable (invInfo X a n) P :=
  measurableInverse.comp_aemeasurable (curvMeas ident ma ma n)

/-- Assumptions are stated on the law of one observation and the sampling
    scheme. No consistency of the fitted parameter is presumed. -/
structure Regular (P : Measure Ω) (X : ℕ → Ω → E × ℝ) (b : E) (J : (E →L[ℝ] E)ˣ) : Prop where
  independent : iIndepFun X P
  identical : ∀ i, IdentDistrib (X i) (X 0) P P
  moment : MemLp (fun ω => grad (X 0 ω) b) 2 P
  center : ∫ ω, grad (X 0 ω) b ∂P = 0
  integrable : Integrable (fun ω => secant (X 0 ω) b b) P
  population : ∫ ω, secant (X 0 ω) b b ∂P = J.val
  thirdMoment : Integrable (fun ω => ‖(X 0 ω).1‖ ^ 3) P

variable {J : (E →L[ℝ] E)ˣ}

/-- A.s. uniqueness for all sufficiently large samples, strong consistency,
    convergence of both the integrated and observed Hessians and consistency
    of the inverse observed information. -/
theorem fitLaw (reg : Regular P X b J)
    (fit : ∀ᵐ ω ∂P, solves (fun i => X i ω) (fun n => a n ω)) :
    ∀ᵐ ω ∂P,
      (∀ᶠ n in atTop, ∃! y, gradientAvg (fun i => X i ω) n y = 0) ∧
      Tendsto (fun n => a n ω) atTop (𝓝 b) ∧
      Tendsto (fun n => curv X (fun _ _ => b) a n ω) atTop (𝓝 J.val) ∧
      Tendsto (fun n => curv X a a n ω) atTop (𝓝 J.val) ∧
      Tendsto (fun n => invInfo X a n ω) atTop (𝓝 J.inv) := by
  have mg : Measurable (fun z : E × ℝ => grad z b) :=
    (gradContinuous.comp (continuous_id.prodMk continuous_const)).measurable
  have mh : Measurable (fun z : E × ℝ => secant z b b) :=
    (secantContinuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).measurable
  have ml : Measurable (fun z : E × ℝ => ‖z.1‖^3) := by fun_prop
  have g := strong_law_ae (fun i ω => grad (X i ω) b)
    (reg.moment.integrable (by norm_num))
    (fun _ _ h => (reg.independent.comp _ (fun _ => mg)).indepFun h)
    (fun i => (reg.identical i).comp mg)
  have H := strong_law_ae (fun i ω => secant (X i ω) b b) reg.integrable
    (fun _ _ h => (reg.independent.comp _ (fun _ => mh)).indepFun h)
    (fun i => (reg.identical i).comp mh)
  have L := strong_law_ae_real (fun i ω => ‖(X i ω).1‖ ^ 3) reg.thirdMoment
    (fun _ _ h => (reg.independent.comp _ (fun _ => ml)).indepFun h)
    (fun i => (reg.identical i).comp ml)
  rw [reg.center] at g
  rw [reg.population] at H
  filter_upwards [g,H,L,fit] with ω hg hh hl hf
  let z := fun i => X i ω
  obtain ⟨unique,ca⟩ := consistentFit z _ b J _ hf hg hh hl
  have lim (u v : ℕ → E) (hu : Tendsto u atTop (𝓝 b)) (hv : Tendsto v atTop (𝓝 b)) :
      Tendsto (fun n => curvatureAvg z n (u n) (v n)) atTop (𝓝 J.val) := by
    have bound := hl.mul ((hu.sub_const b).norm.add (hv.sub_const b).norm)
    simp only [sub_self,norm_zero,add_zero,mul_zero] at bound
    have small : Tendsto (fun n => curvatureAvg z n (u n) (v n) - curvatureAvg z n b b)
        atTop (𝓝 0) := squeeze_zero_norm (fun n => sampleBound z b n (u n) (v n)) bound
    have t : Tendsto (fun n => curvatureAvg z n b b) atTop (𝓝 J.val) := hh
    simpa only [sub_add_cancel,zero_add] using small.add t
  have obs := lim _ _ ca ca
  refine ⟨unique,ca,lim _ _ tendsto_const_nhds ca,obs,?_⟩
  have inv := (NormedRing.inverse_continuousAt J).tendsto.comp obs
  rw [Ring.inverse_unit] at inv
  exact inv

end TopicsSampling.Logit
