import TopicsLean.Synthetic

namespace TopicsLean.Kalman
open Matrix Finset
noncomputable section
variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
/-- A left inverse V for the precision of the joint least squares
    calculation gives the residual covariance. A is prior precision
    and B is measurement precision. -/
theorem residual (P A V : Matrix I I ℝ) (B : Matrix J J ℝ) (H : Matrix J I ℝ)
    (prior : A*P=1) (post : V*(A+Hᵀ*B*H)=1) :
    P - (V*Hᵀ*B)*H*P = V := by
  have h := congrArg (fun M => M*P) post
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,prior,
    Matrix.mul_one,Matrix.one_mul] at h
  simp only [Matrix.mul_assoc]
  exact sub_eq_of_eq_add h.symm

theorem normalGain (P A V : Matrix I I ℝ) (B R : Matrix J J ℝ) (H : Matrix J I ℝ)
    (prior : A*P=1) (post : V*(A+Hᵀ*B*H)=1) (noise : B*R=1) :
    (V*Hᵀ*B)*(H*P*Hᵀ+R) = P*Hᵀ := by
  have h := congrArg (fun M => M*Hᵀ) (residual P A V B H prior post)
  simp only [Matrix.sub_mul,Matrix.mul_assoc] at h
  simp only [Matrix.mul_add,Matrix.mul_assoc,noise,Matrix.mul_one]
  exact (add_comm _ _).trans (eq_add_of_sub_eq h).symm

omit [DecidableEq J] in
theorem normalMean (A V : Matrix I I ℝ) (B : Matrix J J ℝ) (H : Matrix J I ℝ)
    (post : V*(A+Hᵀ*B*H)=1) (m : I → ℝ) (y : J → ℝ) :
    V *ᵥ (A *ᵥ m + Hᵀ *ᵥ (B *ᵥ y)) =
    m + (V*Hᵀ*B) *ᵥ (y-H *ᵥ m) := by
  have e := congrArg (fun M => M *ᵥ m) post
  simp only [Matrix.mul_add,add_mulVec,one_mulVec,← mulVec_mulVec] at e
  simp only [mulVec_add,mulVec_sub,← mulVec_mulVec]
  rw [← sub_eq_iff_eq_add.mpr e.symm]
  abel

end
end TopicsLean.Kalman
