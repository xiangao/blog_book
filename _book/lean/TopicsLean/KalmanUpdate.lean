import TopicsLean.Synthetic

namespace TopicsLean.Kalman
open Matrix Finset
noncomputable section
variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

/-- Covariance after a linear prediction plus noise. C is the cross
    covariance between the state and the noise. -/
def propagation (P : Matrix I I ℝ) (A : Matrix J I ℝ) (Q : Matrix J J ℝ)
    (C : Matrix I J ℝ) := A*P*Aᵀ + A*C + Cᵀ*Aᵀ + Q

omit [Fintype J] in
theorem independentNoise (P : Matrix I I ℝ) (A : Matrix J I ℝ) (Q : Matrix J J ℝ) :
    propagation P A Q 0 = A*P*Aᵀ+Q := by simp [propagation]

/-- The gain K satisfies the covariance normal equations K S = B.
    S is the innovation covariance. -/
def risk (P : Matrix I I ℝ) (B : Matrix I J ℝ) (S : Matrix J J ℝ) (L : Matrix I J ℝ) :=
  P-L*Bᵀ-B*Lᵀ+L*S*Lᵀ

omit [Fintype I] in
theorem excess (P : Matrix I I ℝ) (B : Matrix I J ℝ) (S : Matrix J J ℝ)
    (K L : Matrix I J ℝ) (sym : Sᵀ = S) (eq : K*S=B) :
    risk P B S L = (P-K*S*Kᵀ)+(L-K)*S*(L-K)ᵀ := by
  subst B
  simp only [risk,transpose_mul,sym,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

theorem gainOptimal (P : Matrix I I ℝ) (B : Matrix I J ℝ) (S : Matrix J J ℝ)
    (K L : Matrix I J ℝ) (h : S.PosSemidef) (eq : K*S=B) :
    (risk P B S L - risk P B S K).PosSemidef := by
  have sym : Sᵀ = S := by simpa using h.isHermitian.eq
  rw [excess _ _ _ _ L sym eq,excess _ _ _ _ K sym eq]
  simpa using h.mul_mul_conjTranspose_same (L-K)

/-- Using the observation model Y = H X + noise, the residual form
    of the update also includes the measurement noise term. -/
theorem joseph [DecidableEq I] (P : Matrix I I ℝ) (R : Matrix J J ℝ)
    (H : Matrix J I ℝ) (K : Matrix I J ℝ) (hp : Pᵀ=P) (hr : Rᵀ=R)
    (eq : K*(H*P*Hᵀ+R)=P*Hᵀ) :
    (1-K*H)*P*(1-K*H)ᵀ+K*R*Kᵀ = P-K*(H*P*Hᵀ+R)*Kᵀ := by
  have h := congrArg (fun M => K*Mᵀ) eq
  have e := congrArg (fun M => M*Kᵀ) eq
  simp only [transpose_sub,transpose_one,transpose_mul,transpose_transpose,transpose_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_add,Matrix.add_mul,one_mul,mul_one,Matrix.mul_assoc,hp,hr] at e h ⊢
  conv_lhs =>
    lhs
    rhs
    lhs
    rw [← e]
  rw [← h]
  abel

end
end TopicsLean.Kalman
