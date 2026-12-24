module
public import TopicsSampling.JointVariance

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Matrix RealInnerProductSpace
open scoped Topology Matrix

namespace TopicsSampling.LinearScore

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Row (EuclideanSpace ℝ ι)}
    {J : ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι))ˣ}
    {b : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {q : ℕ}
set_option maxHeartbeats 180000

theorem gaussianQuadratic (C : Matrix (Fin q) (Fin q) ℝ) (rank : IsUnit C.det) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin q) => (C *ᵥ z.ofLp) ⬝ᵥ
      (C*Cᵀ)⁻¹ *ᵥ (C *ᵥ z.ofLp)) (EconometricsGuide.Wald.chiSquare q) (stdGaussian _) := by
  have eq : (fun z : EuclideanSpace ℝ (Fin q) => (C *ᵥ z.ofLp) ⬝ᵥ
      (C*Cᵀ)⁻¹ *ᵥ (C *ᵥ z.ofLp)) = (fun z => ‖z‖^2) := by
    funext z
    have h := factorQuadratic (C⁻¹)ᵀ (WithLp.toLp 2 (C *ᵥ z.ofLp))
    rw [transpose_transpose,WithLp.ofLp_toLp,mulVec_mulVec,nonsing_inv_mul _ rank,one_mulVec,
      WithLp.toLp_ofLp,transpose_nonsing_inv,← Matrix.mul_inv_rev] at h
    exact h.symm
  rw [eq]
  refine ⟨by fun_prop,?_⟩
  rw [← map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  exact Eventually.of_forall fun x => EuclideanSpace.real_norm_sq_eq _

theorem inversion : Measurable (fun A : Matrix (Fin q) (Fin q) ℝ => A⁻¹) := by
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

/-- Any fixed number of restrictions, including the two coefficients on
    the unit means. The rows are independent clusters with a common law.
    The finite-sample multiplier may depend on the observed cluster sizes. -/
theorem jointWald (reg : Regular P X b J) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪score b (X 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (D : Fin q → EuclideanSpace ℝ ι →L[ℝ] ℝ) (C : Matrix (Fin q) (Fin q) ℝ)
    (factor : ∀ t : EuclideanSpace ℝ (Fin q),
      (∫ ω, ((∑ i, t i • D i).comp J.inv (score b (X 0 ω)))^2 ∂P) =
      ‖WithLp.toLp 2 (Cᵀ *ᵥ t.ofLp)‖^2)
    (rank : IsUnit C.det) {k : ℕ → Ω → ℝ}
    (mk : ∀ n, AEMeasurable (k n) P)
    (ck : ∀ᵐ ω ∂P, Tendsto (fun n => k n ω) atTop (𝓝 1)) :
    TendstoInDistribution (fun n ω => (restrictions D X b n ω).ofLp ⬝ᵥ
      (k n ω • clusterCov D X n ω)⁻¹ *ᵥ (restrictions D X b n ω).ofLp)
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare q) := by
  let B : ℕ → Ω → Fin q → Fin q → ℝ := fun n ω i j => ((k n ω • clusterCov D X n ω : Matrix (Fin q) (Fin q) ℝ)⁻¹) i j
  have m (n) : AEMeasurable (B n) P :=
    inversion.comp_aemeasurable ((mk n).smul (clusterMeas reg D n))
  have h : TendstoInMeasure P B atTop (fun _ i j => ((C*Cᵀ)⁻¹) i j) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (m n).aestronglyMeasurable)
    filter_upwards [ck,clusterLimit reg D C factor] with ω a v
    have l := a.smul v
    rw [one_smul] at l
    have u : ContinuousAt Ring.inverse (C*Cᵀ).det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      apply continuousAt_inv₀
      rw [det_mul,det_transpose]
      exact (rank.mul rank).ne_zero
    exact (continuousAt_matrix_inv (C*Cᵀ) u).tendsto.comp l
  have lim := (joint reg psd cov D C factor).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun t : EuclideanSpace ℝ (Fin q) × (Fin q → Fin q → ℝ) =>
      ∑ i, t.1 i * ∑ j, t.2 i j * t.1 j) (by fun_prop) h m
  exact Ratio.changeLaw lim (gaussianQuadratic C rank)

end TopicsSampling.LinearScore
