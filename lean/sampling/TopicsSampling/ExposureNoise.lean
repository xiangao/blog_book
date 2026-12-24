module
public import TopicsSampling.EnergyDirection

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace TopicsSampling.Exposure
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

theorem noise (a : I → ℝ) (m : ℝ) :
    HasLaw (fun u : EuclideanSpace ℝ I => m + a ⬝ᵥ u.ofLp)
      (gaussianReal m (a ⬝ᵥ a).toNNReal) (stdGaussian _) := by
  let x : EuclideanSpace ℝ I := WithLp.toLp 2 a
  let L := innerSL ℝ x
  have h : HasLaw L (gaussianReal 0 (a ⬝ᵥ a).toNNReal) (stdGaussian _) := by
    refine ⟨L.continuous.aemeasurable, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal L,variance_dual_stdGaussian,
      integral_strongDual_stdGaussian]
    simp only [L,innerSL_apply_norm,EuclideanSpace.norm_sq_eq]
    simp [x,dotProduct,← pow_two]
  have e : (fun u : EuclideanSpace ℝ I => a ⬝ᵥ u.ofLp) = ⇑L := by
    funext u
    simp [L,innerSL_apply_apply,EuclideanSpace.inner_eq_star_dotProduct,x,
      dotProduct_comm]
  simpa only [← e,zero_add] using gaussianReal_const_add h m

/-- Concatenate the two disjoint groups of observations, with negative
    coefficients for the controls. Neither vector has to be nonnegative. -/
theorem noiseDiff (a : I → ℝ) (b : J → ℝ) (m : ℝ) :
    HasLaw (fun u : EuclideanSpace ℝ (I ⊕ J) =>
      m + a ⬝ᵥ (fun i => u (Sum.inl i)) - b ⬝ᵥ (fun j => u (Sum.inr j)))
      (gaussianReal m (a ⬝ᵥ a + b ⬝ᵥ b).toNNReal) (stdGaussian _) := by
  simpa [dotProduct,Fintype.sum_sum_type,sub_eq_add_neg,add_assoc,Finset.sum_neg_distrib]
    using noise (Sum.elim a (-b)) m

end
end TopicsSampling.Exposure
