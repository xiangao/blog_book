module
public import TopicsSampling.Information
public import TopicsSampling.Slope

@[expose] public section
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.Logit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- D M D' in the Euclidean representation of the derivative. -/
noncomputable def quad (M : E →L[ℝ] E) (D : E →L[ℝ] ℝ) :=
  D (M ((InnerProductSpace.toDual ℝ E).symm D))

theorem quadContinuous : Continuous (quad (E := E)).uncurry := by
  unfold Function.uncurry quad
  exact continuous_snd.clm_apply (continuous_fst.clm_apply
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp continuous_snd))

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → EuclideanSpace ℝ ι × ℝ} {a : ℕ → Ω → EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι}
  {J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ} {S : Matrix ι ι ℝ}

/-- The Gaussian law after inverse curvature and one scalar derivative.
    S represents J in coordinates. -/
theorem projection (psd : S.PosSemidef)
    (rep : ∀ t : EuclideanSpace ℝ ι, t ⬝ᵥ S *ᵥ t = ⟪t,J.val t⟫)
    (D : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    HasLaw (fun z => D (-(J.inv z))) (gaussianReal 0 (quad J.inv D).toNNReal)
      (multivariateGaussian 0 S) := by
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let L := D.comp (-J.inv)
  let t := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm L
  let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm D
  have tv (w : EuclideanSpace ℝ ι) : ⟪t,w⟫ = D (-(J.inv w)) := InnerProductSpace.toDual_symm_apply
  have sq : ⟪t,J.val t⟫ = quad J.inv D := by
    rw [tv,← mul_apply_eq_comp,J.inv_val,one_apply_eq_self,map_neg]
    have dv : ⟪v,t⟫ = D t := InnerProductSpace.toDual_symm_apply
    rw [← dv,real_inner_comm t v,tv,map_neg,neg_neg]
    rfl
  have gauss := IsGaussian.map_eq_gaussianReal (μ := Q) (innerSL ℝ t)
  have mean : ∫ z, (innerSL ℝ t) z ∂Q = 0 := by
    rw [(innerSL ℝ t).integral_comp_id_comm IsGaussian.integrable_id]
    simp [Q]
  have variance : Var[⇑(innerSL ℝ t); Q] = quad J.inv D := by
    change Var[fun z => ⟪t,z⟫; Q] = _
    rw [← covariance_self, ← covarianceBilin_apply_eq_cov,
      covarianceBilin_multivariateGaussian psd,rep,sq]
    · exact IsGaussian.memLp_two_id
    · fun_prop
  rw [mean,variance] at gauss
  refine ⟨by fun_prop,?_⟩
  rw [show (fun z => D (-(J.inv z))) = ⇑(innerSL ℝ t) from funext fun w => (tv w).symm]
  exact gauss

/-- Chapter 2. Inference for any smooth contrast on a convergent grid.
    The coefficient CLT, inverse information consistency, and variance
    identity are conclusions of the preceding results. -/
theorem fittedWald (reg : Regular P X b J) (model : Binary P (X 0) b)
    (fit : ∀ᵐ ω ∂P, solves (fun i => X i ω) (fun n => a n ω))
    (ma : ∀ n, AEMeasurable (a n) P)
    (psd : S.PosSemidef) (rep : ∀ t : EuclideanSpace ℝ ι, t ⬝ᵥ S *ᵥ t = ⟪t,J.val t⟫)
    {F : ℝ → EuclideanSpace ℝ ι → ℝ} {G : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ}
    (der : ∀ x c, HasFDerivAt (F x) (G x c) c) (h : Continuous G.uncurry)
    {x : ℝ} {r : ℕ → Ω → ℝ} (mr : ∀ n, AEMeasurable (r n) P)
    (hr : ∀ᵐ ω ∂P, Tendsto (fun n => r n ω) atTop (𝓝 x))
    (pos : 0 < quad J.inv (G x b)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (F (r n ω) (a n ω) - F (r n ω) b) /
        Real.sqrt (quad (invInfo X a n ω) (G (r n ω) (a n ω))))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have clt := coefficients reg fit ma psd fun t => (information reg model t).trans (rep t).symm
  have law := fitLaw reg fit
  exact Delta.wald der h ma mr (law.mono fun _ e => e.2.1) hr clt quad quadContinuous
    (invMeas reg.identical ma) (law.mono fun _ e => e.2.2.2.2)
    (projection psd rep (G x b)) pos

end TopicsSampling.Logit
