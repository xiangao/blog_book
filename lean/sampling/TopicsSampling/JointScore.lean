module
public import TopicsSampling.ClusterTest

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Matrix RealInnerProductSpace
open scoped Topology Matrix

namespace TopicsSampling.LinearScore

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Row (EuclideanSpace ℝ ι)}
    {J : ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι))ˣ}
    {b : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {q : ℕ}
set_option maxHeartbeats 1200000

theorem projectedNormal (C : Matrix (Fin q) (Fin q) ℝ) (t : EuclideanSpace ℝ (Fin q)) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin q) => ⟪WithLp.toLp 2 (C *ᵥ z.ofLp),t⟫)
      (gaussianReal 0 (‖WithLp.toLp 2 (Cᵀ *ᵥ t.ofLp)‖^2).toNNReal) (stdGaussian _) := by
  let u : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (Cᵀ *ᵥ t.ofLp)
  have e : (fun z : EuclideanSpace ℝ (Fin q) => ⟪WithLp.toLp 2 (C *ᵥ z.ofLp),t⟫) =
      ⇑(innerSL ℝ u) := by
    funext z
    rw [innerSL_apply_apply,real_inner_comm z u]
    simp [EuclideanSpace.inner_eq_star_dotProduct,u,mulVec_transpose,dotProduct_mulVec]
  rw [e]
  refine ⟨by fun_prop,?_⟩
  rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,
      variance_dual_stdGaussian,innerSL_apply_norm]

noncomputable def restrictions (D : Fin q → EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (X : ℕ → Ω → Row (EuclideanSpace ℝ ι)) (b : EuclideanSpace ℝ ι)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i => Real.sqrt n * (D i (fit X n ω) - D i b)

theorem joint (reg : Regular P X b J) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪score b (X 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (D : Fin q → EuclideanSpace ℝ ι →L[ℝ] ℝ) (C : Matrix (Fin q) (Fin q) ℝ)
    (factor : ∀ t : EuclideanSpace ℝ (Fin q),
      (∫ ω, ((∑ i, t i • D i).comp J.inv (score b (X 0 ω)))^2 ∂P) =
      ‖WithLp.toLp 2 (Cᵀ *ᵥ t.ofLp)‖^2) :
    TendstoInDistribution (restrictions D X b) atTop
      (fun z : EuclideanSpace ℝ (Fin q) => WithLp.toLp 2 (C *ᵥ z.ofLp))
      (fun _ => P) (stdGaussian _) := by
  apply TendstoInDistribution.of_inner
  · have h : Continuous (fun z : EuclideanSpace ℝ (Fin q) => WithLp.toLp 2 (C *ᵥ z.ofLp)) := by
      unfold mulVec dotProduct
      fun_prop
    exact h.aemeasurable
  · intro n
    have h : Continuous (fun a : EuclideanSpace ℝ ι =>
        WithLp.toLp 2 (fun i => Real.sqrt n * (D i a - D i b))) := by fun_prop
    exact h.measurable.comp_aemeasurable (fitMeas reg n)
  intro t
  let L := ∑ i, t i • D i
  have l := contrast reg psd cov L
  have g := projection reg psd cov (L.comp J.inv)
  rw [show (∫ ω, (L.comp J.inv (score b (X 0 ω)))^2 ∂P) = _ from factor t] at g
  have h := Ratio.changeLaw l g
  have e : (fun n ω => ⟪restrictions D X b n ω,t⟫) =
      (fun (n : ℕ) ω => Real.sqrt n * (L (fit X n ω) - L b)) := by
    funext n ω
    simp [restrictions,EuclideanSpace.inner_eq_star_dotProduct,L,
      dotProduct,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [e]
  have z := projectedNormal C t
  refine ⟨h.forall_aemeasurable,z.aemeasurable,?_⟩
  convert! h.tendsto using 2
  apply congrArg nhds
  apply ProbabilityMeasure.toMeasure_injective
  exact z.map_eq.trans Measure.map_id.symm

end TopicsSampling.LinearScore
