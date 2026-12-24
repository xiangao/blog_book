module
public import TopicsSampling.ClusterTest

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.ClusterSlope
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ℕ → Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}

/-- A whole cluster supplies one vector, including every score contribution
    from its observed history. Dependence inside that vector is unrestricted. -/
theorem projected (hx : MemLp (X 0) 2 P) (zero : ∫ ω, X 0 ω ∂P = 0)
    (psd : S.PosSemidef) (cov : ∀ t : EuclideanSpace ℝ ι,
      Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (D : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    HasLaw D (gaussianReal 0 (∫ ω, (D (X 0 ω))^2 ∂P).toNNReal) (multivariateGaussian 0 S) := by
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let t := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm D
  have tv (x) : ⟪t,x⟫ = D x := InnerProductSpace.toDual_symm_apply
  have gauss := IsGaussian.map_eq_gaussianReal (μ := Q) (innerSL ℝ t)
  have mean : ∫ z, (innerSL ℝ t) z ∂Q = 0 := by
    rw [(innerSL ℝ t).integral_comp_id_comm IsGaussian.integrable_id]
    simp [Q]
  have v : Var[⇑(innerSL ℝ t); Q] = ∫ ω, (D (X 0 ω))^2 ∂P := by
    change Var[fun z => ⟪t,z⟫; Q] = _
    rw [← covariance_self,← covarianceBilin_apply_eq_cov,
      covarianceBilin_multivariateGaussian psd,← cov]
    · have eq : (fun ω => ⟪X 0 ω,t⟫) = fun ω => D (X 0 ω) := by
        funext ω
        rw [real_inner_comm,tv]
      rw [eq,variance_eq_sub (hx.continuousLinearMap_comp D)]
      have h := D.integral_comp_comm (hx.integrable (by norm_num))
      simp only [zero,map_zero] at h
      simp [h]
    · exact IsGaussian.memLp_two_id
    · fun_prop
  rw [mean,v] at gauss
  refine ⟨by fun_prop,?_⟩
  exact (congrArg (fun f => Q.map f)
    (show ⇑D = ⇑(innerSL ℝ t) from funext fun w => (tv w).symm)).trans gauss

omit [DecidableEq ι] [IsProbabilityMeasure P] in
/-- The fitted score contributions may all use the same estimated
    parameters. A vanishing bound on their mean squared deviations
    suffices for the cluster variance estimate. -/
theorem variance (hx : MemLp (X 0) 2 P) (ind : iIndepFun X P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P) (D : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (u : ℕ → Ω → ℕ → ℝ)
    (close : ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ range n, (u n ω i-D (X i ω))^2)/(n:ℝ))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ range n, (u n ω i)^2)/(n:ℝ))
      atTop (𝓝 (∫ ω, (D (X 0 ω))^2 ∂P)) := by
  have ll := Ratio.average ind ident (f := fun x => (D x)^2) (by fun_prop)
    (hx.continuousLinearMap_comp D).integrable_sq
  filter_upwards [ll,close] with ω h l
  let r := fun n i => u n ω i-D (X i ω)
  let p := fun i => D (X i ω)
  have v : Tendsto (fun n => (∑ i ∈ range n, r n i*p i)/(n:ℝ)) atTop (𝓝 0) := by
    have t := (l.mul h).sqrt
    rw [zero_mul,Real.sqrt_zero] at t
    apply squeeze_zero_norm _ t
    intro n
    simp only [Real.norm_eq_abs,Ratio.avg]
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [div_pow,div_mul_div_comm,pow_two (n:ℝ)]
    exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq (range n) (r n) p) (by positivity)
  have f := l.add ((v.const_mul 2).add h)
  rw [mul_zero,zero_add,zero_add] at f
  apply f.congr'
  filter_upwards with n
  simp only [Ratio.avg,r,p,← mul_div_assoc,mul_sum,← add_div,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- The score equation along the coefficient segment supplies A and
    the slope contrast along that segment supplies G. The observed
    covariate grid can be random and is held fixed in both terms of gap.
    n counts independent units, not dates. -/
theorem wald (hx : MemLp (X 0) 2 P) (zero : ∫ ω, X 0 ω ∂P = 0)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (psd : S.PosSemidef) (cov : ∀ t : EuclideanSpace ℝ ι,
      Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t)
    {A : ℕ → Ω → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    {G : ℕ → Ω → (EuclideanSpace ℝ ι →L[ℝ] ℝ)}
    {J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ}
    {D : EuclideanSpace ℝ ι →L[ℝ] ℝ} {gap : ℕ → Ω → ℝ}
    (ma : ∀ n, AEMeasurable (A n) P) (mg : ∀ n, AEMeasurable (G n) P)
    (mf : ∀ n, AEMeasurable (gap n) P)
    (lim : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 J.val) ∧
      Tendsto (fun n => G n ω) atTop (𝓝 D))
    (root : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ d, A n ω d = (n:ℝ)⁻¹ • ∑ i ∈ range n, X i ω ∧
       gap n ω = G n ω d)
    {u : ℕ → Ω → ℕ → ℝ} (mu : ∀ n i, AEMeasurable (fun ω => u n ω i) P)
    (close : ∀ᵐ ω ∂P, Tendsto (fun n =>
      (∑ i ∈ range n, (u n ω i-D (J.inv (X i ω)))^2)/(n:ℝ)) atTop (𝓝 0))
    {k : ℕ → Ω → ℝ} (mk : ∀ n, AEMeasurable (k n) P)
    (ck : ∀ᵐ ω ∂P, Tendsto (fun n => k n ω) atTop (𝓝 1))
    (pos : 0 < ∫ ω, (D (J.inv (X 0 ω)))^2 ∂P) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt n * gap n ω / Real.sqrt (k n ω * ((∑ i ∈ range n, (u n ω i)^2)/(n:ℝ))))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  let g := fun n ω => (G n ω).comp (Ring.inverse (A n ω))
  have m (n) : AEMeasurable (g n) P := by
    have h : Continuous (fun z : (EuclideanSpace ℝ ι →L[ℝ] ℝ) ×
        (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) => z.1.comp z.2) := by fun_prop
    exact h.measurable.comp_aemeasurable ((mg n).prodMk
      (Logit.measurableInverse.comp_aemeasurable (ma n)))
  have l : TendstoInMeasure P g atTop (fun _ => D.comp J.inv) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (m n).aestronglyMeasurable)
    filter_upwards [lim] with ω h
    have iv := (NormedRing.inverse_continuousAt J).tendsto.comp h.1
    rw [Ring.inverse_unit] at iv
    have c : Continuous (fun z : (EuclideanSpace ℝ ι →L[ℝ] ℝ) ×
        (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) => z.1.comp z.2) := by fun_prop
    exact (c.tendsto _).comp (h.2.prodMk_nhds iv)
  have c := EconometricsGuide.ScoreCLT.iidScore P X hx zero ind ident S psd cov
  have h := c.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι →L[ℝ] ℝ) => z.2 z.1) (by fun_prop) l m
  have law := projected hx zero psd cov (D.comp J.inv)
  refine Ratio.student (V := fun n ω => k n ω * ((∑ i ∈ range n, (u n ω i)^2)/(n:ℝ)))
    (Ratio.transfer h (fun n => (mf n).const_mul _) ?_) law ?_ ?_ pos
  · filter_upwards [lim,root] with ω hg hr
    filter_upwards [hr,hg.1.eventually (Units.isOpen.mem_nhds J.isUnit)] with n hn hu
    obtain ⟨d,hd,e⟩ := hn
    have r : Real.sqrt n * (n:ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
      nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      by_cases hs : Real.sqrt n = 0
      · simp [hs]
      field_simp
    change _ = g n ω ((Real.sqrt n)⁻¹ • ∑ i ∈ range n, X i ω)
    rw [← r,mul_smul,← hd,map_smul,smul_eq_mul,e]
    simp only [g,ContinuousLinearMap.comp_apply,← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ hu,one_apply_eq_self]
  · intro n
    exact (mk n).mul ((Finset.aemeasurable_fun_sum (range n)
      (fun i _ => (mu n i).pow_const 2)).div_const _)
  · filter_upwards [ck,variance hx ind ident (D.comp J.inv) u close] with ω hk hs
    simpa using hk.mul hs

end TopicsSampling.ClusterSlope
