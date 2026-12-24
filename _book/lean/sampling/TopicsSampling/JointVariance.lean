module
public import TopicsSampling.JointScore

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

/-- Polarization builds all off-diagonal terms from the same fitted residuals. -/
noncomputable def clusterCov (D : Fin q → EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (X : ℕ → Ω → Row (EuclideanSpace ℝ ι)) (n : ℕ) (ω : Ω) :
    Matrix (Fin q) (Fin q) ℝ :=
  fun i j => (sandwich (D i + D j) X n ω - sandwich (D i) X n ω - sandwich (D j) X n ω)/2

theorem factorQuadratic (C : Matrix (Fin q) (Fin q) ℝ) (t : EuclideanSpace ℝ (Fin q)) :
    ‖WithLp.toLp 2 (Cᵀ *ᵥ t.ofLp)‖^2 = t.ofLp ⬝ᵥ (C * Cᵀ) *ᵥ t.ofLp := by
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,
    ← mulVec_mulVec,dotProduct_mulVec,mulVec_transpose]
  simp

omit [DecidableEq ι] in
theorem clusterLimit (reg : Regular P X b J)
    (D : Fin q → EuclideanSpace ℝ ι →L[ℝ] ℝ) (C : Matrix (Fin q) (Fin q) ℝ)
    (factor : ∀ t : EuclideanSpace ℝ (Fin q),
      (∫ ω, ((∑ i, t i • D i).comp J.inv (score b (X 0 ω)))^2 ∂P) =
      ‖WithLp.toLp 2 (Cᵀ *ᵥ t.ofLp)‖^2) :
    ∀ᵐ ω ∂P, Tendsto (fun n => clusterCov D X n ω) atTop (𝓝 (C*Cᵀ)) := by
  have diag (i : Fin q) : (∫ ω, ( (D i).comp J.inv (score b (X 0 ω)))^2 ∂P) =
      (C * Cᵀ) i i := by
    have h := factor (WithLp.toLp 2 (Pi.single i 1))
    rw [factorQuadratic] at h
    simpa [Pi.single_apply] using h
  have pair (i j : Fin q) : (∫ ω, ((D i+D j).comp J.inv (score b (X 0 ω)))^2 ∂P) =
      (C * Cᵀ) i i + (C * Cᵀ) j i + ((C * Cᵀ) i j + (C * Cᵀ) j j) := by
    have h := factor (WithLp.toLp 2 (Pi.single i 1 + Pi.single j 1))
    rw [factorQuadratic] at h
    simpa [Pi.single_apply,add_smul,sum_add_distrib,mulVec_add,add_dotProduct,
      dotProduct_add] using h
  have entry (i j : Fin q) : ∀ᵐ ω ∂P,
      Tendsto (fun n => clusterCov D X n ω i j) atTop (𝓝 ((C*Cᵀ) i j)) := by
    filter_upwards [consistent reg (D i+D j),consistent reg (D i),consistent reg (D j)]
      with ω a c d
    have lim := ((a.sub c).sub d).div_const 2
    rw [pair,diag,diag,show (C*Cᵀ) j i = (C*Cᵀ) i j by
      simp [Matrix.mul_apply,mul_comm]] at lim
    convert! lim using 2
    ring
  have all := ae_all_iff.mpr (fun i => ae_all_iff.mpr (entry i))
  filter_upwards [all] with ω h
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

omit [DecidableEq ι] [IsProbabilityMeasure P] in
theorem clusterMeas (reg : Regular P X b J) (D : Fin q → EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (n : ℕ) : AEMeasurable (clusterCov D X n) P := by
  exact AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j =>
    (((sandwichMeas reg (D i+D j) n).sub (sandwichMeas reg (D i) n)).sub
      (sandwichMeas reg (D j) n)).div_const _

end TopicsSampling.LinearScore
