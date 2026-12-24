module
public import TopicsSampling.FitLaw

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.Logit
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → EuclideanSpace ℝ ι × ℝ} {a : ℕ → Ω → EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι}
    {J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ} {S : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem scoreEquation (z : ℕ → EuclideanSpace ℝ ι × ℝ) (n : ℕ) (x y : EuclideanSpace ℝ ι)
    (root : gradientAvg z n y = 0) (unit : IsUnit (curvatureAvg z n x y)) :
    Real.sqrt n • (y - x) = -(Ring.inverse (curvatureAvg z n x y)
      ((Real.sqrt n)⁻¹ • ∑ i ∈ range n, grad (z i) x)) := by
  have scale : Real.sqrt n * (n:ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    by_cases h : Real.sqrt n = 0
    · simp [h]
    field_simp
  have eq : curvatureAvg z n x y (Real.sqrt n • (y - x)) =
      -((Real.sqrt n)⁻¹ • ∑ i ∈ range n, grad (z i) x) := by
    rw [map_smul,sampleExpand,root,zero_sub,smul_neg,gradientAvg,smul_smul,scale]
  have u := congrArg (fun w => Ring.inverse (curvatureAvg z n x y) w) eq
  simpa only [← mul_apply_eq_comp,Ring.inverse_mul_cancel _ unit,one_apply_eq_self,map_neg] using u

/-- A measurable root selector has the Gaussian inverse-curvature limit.
    Only eventual existence is needed. The sign is negative because the
    score used here differentiates negative log likelihood. -/
theorem coefficients (reg : Regular P X b J)
    (fit : ∀ᵐ ω ∂P, solves (fun i => X i ω) (fun n => a n ω))
    (ma : ∀ n, AEMeasurable (a n) P) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪grad (X 0 ω) b,t⟫; P] = t ⬝ᵥ S *ᵥ t) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (a n ω - b))
      atTop (fun z : EuclideanSpace ℝ ι => -(J.inv z)) (fun _ => P) (multivariateGaussian 0 S) := by
  have mg : Measurable (fun z : EuclideanSpace ℝ ι × ℝ => grad z b) :=
    (gradContinuous.comp (continuous_id.prodMk continuous_const)).measurable
  have clt := EconometricsGuide.ScoreCLT.iidScore P (fun i ω => grad (X i ω) b)
    reg.moment reg.center (reg.independent.comp _ (fun _ => mg))
    (fun i => (reg.identical i).comp mg) S psd cov
  let H := curv X (fun _ _ => b) a
  let W := fun n ω => Ring.inverse (H n ω)
  have mw : ∀ n, AEMeasurable (W n) P := fun n =>
    measurableInverse.comp_aemeasurable
      (curvMeas reg.identical (fun _ => aemeasurable_const) ma n)
  have law := fitLaw reg fit
  have lim : TendstoInMeasure P W atTop (fun _ => J.inv) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (mw n).aestronglyMeasurable)
    filter_upwards [law] with ω hω
    have inv := (NormedRing.inverse_continuousAt J).tendsto.comp hω.2.2.1
    rw [Ring.inverse_unit] at inv
    exact inv
  have j := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) => -(z.2 z.1)) (by fun_prop) lim mw
  refine Ratio.transfer j (fun n => ((ma n).sub (aemeasurable_const (b := b))).const_smul (Real.sqrt n)) ?_
  filter_upwards [law,fit] with ω hω hf
  have u : ∀ᶠ n in atTop, IsUnit (H n ω) :=
    hω.2.2.1.eventually (Units.isOpen.mem_nhds J.isUnit)
  filter_upwards [hω.1,u] with n hr hn
  exact scoreEquation (fun i => X i ω) n b (a n ω) (hf n hr.exists) hn

end TopicsSampling.Logit
