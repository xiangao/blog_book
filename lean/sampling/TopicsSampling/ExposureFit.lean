module
public import TopicsSampling.SpatialFit

@[expose] public section
open Matrix Finset
namespace TopicsSampling.Exposure
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

/-- For one joint exposure use the pooled design restricted to its
    independent columns. w is the normalized residual weight (zero
    outside the target group). t is the target group's mean feature row. -/
def augmented (X : Matrix I J ℝ) (w y : I → ℝ) (t b : J → ℝ) :=
  t ⬝ᵥ b + w ⬝ᵥ (y-X *ᵥ b)

def weights (X : Matrix I J ℝ) (w : I → ℝ) (v : J → ℝ) := w + X *ᵥ v

theorem balanced (X : Matrix I J ℝ) (w : I → ℝ) (t v : J → ℝ)
    (h : (Xᵀ*X) *ᵥ v = t-Xᵀ *ᵥ w) : Xᵀ *ᵥ weights X w v = t := by
  rw [weights,mulVec_add,mulVec_mulVec,h,add_sub_cancel]

theorem solve [DecidableEq J] (X : Matrix I J ℝ) (w : I → ℝ) (t : J → ℝ)
    (h : IsUnit (Xᵀ*X).det) :
    Xᵀ *ᵥ weights X w ((Xᵀ*X)⁻¹ *ᵥ (t-Xᵀ *ᵥ w)) = t := by
  apply balanced
  rw [mulVec_mulVec,mul_nonsing_inv _ h,one_mulVec]

theorem exactFit (X : Matrix I J ℝ) (w y : I → ℝ) (t v b : J → ℝ)
    (bal : Xᵀ *ᵥ weights X w v = t)
    (fit : Xᵀ *ᵥ (y-X *ᵥ b) = 0) :
    augmented X w y t b = weights X w v ⬝ᵥ y := by
  have orth : (X *ᵥ v) ⬝ᵥ (y-X *ᵥ b) = 0 := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,fit,zero_dotProduct]
  have e : weights X w v ⬝ᵥ (y-X *ᵥ b) = w ⬝ᵥ (y-X *ᵥ b) := by
    rw [weights,add_dotProduct,orth,add_zero]
  rw [augmented,← e,dotProduct_sub,dotProduct_mulVec,← mulVec_transpose,bal]
  ring

theorem center (X : Matrix I J ℝ) (a ε : I → ℝ) (t b : J → ℝ)
    (bal : Xᵀ *ᵥ a = t) :
    a ⬝ᵥ (X *ᵥ b + ε) = t ⬝ᵥ b + a ⬝ᵥ ε := by
  rw [dotProduct_add,dotProduct_mulVec,← mulVec_transpose,bal]

/-- The component of w orthogonal to the design adds nonnegative
    conditional variance when the independent shocks have variance one. -/
theorem variance (X : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ)
    (h : Xᵀ *ᵥ a = Xᵀ *ᵥ (X *ᵥ b)) :
    a ⬝ᵥ a = (X *ᵥ b) ⬝ᵥ (X *ᵥ b) + (a-X *ᵥ b) ⬝ᵥ (a-X *ᵥ b) := by
  have e : a ⬝ᵥ (X *ᵥ b) = (X *ᵥ b) ⬝ᵥ (X *ᵥ b) := by
    rw [dotProduct_mulVec,← mulVec_transpose,h,mulVec_transpose,← dotProduct_mulVec]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (X *ᵥ b) a,e]
  ring

/-- At a sparse exposure, a nearly vanishing feature direction can
    force a large noise variance for *every* balanced weight vector. -/
theorem lower (X : Matrix I J ℝ) (a : I → ℝ) (t b : J → ℝ)
    (bal : Xᵀ *ᵥ a = t) :
    (t ⬝ᵥ b)^2 ≤ (a ⬝ᵥ a) * ((X *ᵥ b) ⬝ᵥ (X *ᵥ b)) := by
  rw [← bal,mulVec_transpose,← dotProduct_mulVec]
  simpa [dotProduct,pow_two] using sum_mul_sq_le_sq_mul_sq univ a (X *ᵥ b)

end
end TopicsSampling.Exposure
