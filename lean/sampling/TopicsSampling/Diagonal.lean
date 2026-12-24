module
public import TopicsSampling.HC1

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.Ratio
variable {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- At most one score coordinate is nonzero for each observation. -/
theorem disjointSq (x t : G → ℝ) (h : ∀ i j, i ≠ j → x i * x j = 0) :
    (∑ i, t i * x i) ^ 2 = ∑ i, t i ^ 2 * x i ^ 2 := by
  rw [pow_two,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_eq_single i]
  · ring
  · intro j _ hj
    linear_combination (t i * t j) * h i j hj.symm
  · simp

/-- Centering plus disjointness implies the diagonal covariance form. -/
theorem disjointVariance [IsFiniteMeasure P] (Y : Ω → EuclideanSpace ℝ G)
    (mom : MemLp Y 2 P) (zero : ∀ i, ∫ ω, Y ω i ∂P = 0)
    (h : ∀ ω i j, i ≠ j → Y ω i * Y ω j = 0) (t : EuclideanSpace ℝ G) :
    Var[fun ω => ⟪Y ω,t⟫; P] =
      t ⬝ᵥ diagonal (fun i => ∫ ω, Y ω i ^ 2 ∂P) *ᵥ t := by
  have m (i : G) := mom.eval_piLp i
  have z : ∫ ω, ⟪Y ω,t⟫ ∂P = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [integral_finsetSum _ (fun i _ => ((m i).integrable (by norm_num)).const_mul (t i))]
    simp [integral_const_mul,zero]
  rw [variance_eq_integral (mom.inner_const t).aemeasurable,z]
  simp only [sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [show ∀ ω, (∑ i, t i * Y ω i)^2 = ∑ i, t i ^ 2 * Y ω i ^ 2 from
    fun ω => disjointSq (Y ω).ofLp t.ofLp (h ω)]
  rw [integral_finsetSum _ (fun i _ => (m i).integrable_sq.const_mul (t i ^ 2))]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul, mulVec_diagonal]
  ring

theorem gaussianContrast (v q : G → ℝ) (nn : 0 ≤ q) :
    HasLaw (fun z : EuclideanSpace ℝ G => ∑ j, v j * z j)
      (gaussianReal 0 (∑ j, v j ^ 2 * q j).toNNReal)
      (multivariateGaussian 0 (diagonal q)) := by
  let t : EuclideanSpace ℝ G := WithLp.toLp 2 v
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ G) (diagonal q)
  have law := IsGaussian.map_eq_gaussianReal (μ := Q) (innerSL ℝ t)
  have mean : ∫ z, (innerSL ℝ t) z ∂Q = 0 := by
    rw [(innerSL ℝ t).integral_comp_id_comm IsGaussian.integrable_id]
    simp [Q]
  have va : Var[⇑(innerSL ℝ t); Q] = ∑ j, v j ^ 2 * q j := by
    change Var[fun z => ⟪t,z⟫; Q] = _
    rw [← covariance_self, ← covarianceBilin_apply_eq_cov,
      covarianceBilin_multivariateGaussian (PosSemidef.diagonal nn)]
    · unfold dotProduct
      apply sum_congr rfl
      intro j _
      rw [mulVec_diagonal]
      change v j * (q j * v j) = _
      ring
    · exact IsGaussian.memLp_two_id
    · fun_prop
  rw [mean,va] at law
  refine ⟨by fun_prop,?_⟩
  have eq : (fun z : EuclideanSpace ℝ G => ∑ j, v j * z j) = ⇑(innerSL ℝ t) := by
    funext z
    change _ = ⟪t,z⟫
    rw [real_inner_comm]
    simp [PiLp.inner_apply, RCLike.inner_apply,t]
  rw [eq]
  exact law

end TopicsSampling.Ratio
