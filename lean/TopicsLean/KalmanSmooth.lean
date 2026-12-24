import TopicsLean.Synthetic

namespace TopicsLean.Kalman
open Matrix Finset
noncomputable section
variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

omit [Fintype I] in
/-- Covariance recursion for the backward step. Decompose the earlier
    state error into a regression residual and G times the next error.
    The residual covariance is P - G S Gᵀ. -/
theorem backward (P : Matrix I I ℝ) (S V : Matrix J J ℝ) (G : Matrix I J ℝ) :
    P-G*S*Gᵀ+G*V*Gᵀ = P+G*(V-S)*Gᵀ := by
  rw [Matrix.mul_sub,Matrix.sub_mul]
  abel

theorem lessUncertain (P : Matrix I I ℝ) (S V : Matrix J J ℝ)
    (G : Matrix I J ℝ) (h : (S-V).PosSemidef) :
    (P-(P+G*(V-S)*Gᵀ)).PosSemidef := by
  have e : P-(P+G*(V-S)*Gᵀ) = G*(S-V)*Gᵀ := by
    simp only [Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [e]
  simpa using h.mul_mul_conjTranspose_same G

theorem filtered (P : Matrix I I ℝ) (S : Matrix J J ℝ)
    (K : Matrix I J ℝ) (h : S.PosSemidef) :
    (P-(P-K*S*Kᵀ)).PosSemidef := by
  rw [sub_sub_cancel]
  simpa using h.mul_mul_conjTranspose_same K

omit [Fintype I] in
/-- For fixed gains, the change arriving at an earlier date from a
    perturbation of a later innovation. -/
theorem revision (m : I → ℝ) (G : Matrix I J ℝ)
    (K : Matrix J T ℝ) (x y : J → ℝ) (δ : T → ℝ) :
    (m+G *ᵥ (x+K *ᵥ δ-y))-(m+G *ᵥ (x-y)) = (G*K) *ᵥ δ := by
  rw [add_sub_add_left_eq_sub,← mulVec_sub,show x + K *ᵥ δ - y - (x - y) = K *ᵥ δ by abel,
    mulVec_mulVec]

/-- The forward map depends only on the selected observations. -/
def update (m : I → ℝ) (K : Matrix I J ℝ) (H : Matrix J I ℝ) (y : J → ℝ) :=
  m+K *ᵥ (y-H *ᵥ m)

omit [Fintype T] in
theorem mask (m : I → ℝ) (K : Matrix I J ℝ) (H : Matrix J I ℝ)
    (select : J → T) (y z : T → ℝ) (fixed : ∀ j, y (select j) = z (select j)) :
    update m K H (y ∘ select) = update m K H (z ∘ select) := by
  rw [show y ∘ select = z ∘ select from funext fixed]

/-- Stable scalar dynamics can reduce variance even before observing
    the next donor. The update can reduce it further. -/
theorem decrease :
    let A : ℝ := 1/2
    let P : ℝ := 4
    let R : ℝ := 2
    let prior := A^2*P+1
    let K := prior/(prior+R)
    prior < P ∧ prior-K^2*(prior+R) = 1 := by norm_num

end
end TopicsLean.Kalman
