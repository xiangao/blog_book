import TopicsLean.Synthetic

namespace TopicsLean.Kalman
open Matrix Finset
noncomputable section
variable {I J T : Type*} [Fintype J] [Fintype T]

/-- Given data through t, write Z for the next state and Y for all
    remaining measurements. Let S = Cov(Z), B = Cov(Z,Y), D = Cov(Y).
    If Y = F Z + new noise uncorrelated with the current and next
    states, then Cov(X,Y) = C Fᵀ and B = S Fᵀ, with C = Cov(X,Z).
    The gain for X factors through the smoother gain G. -/
theorem futureGain (C : Matrix I J ℝ) (S : Matrix J J ℝ)
    (F : Matrix T J ℝ) (D : Matrix T T ℝ)
    (G : Matrix I J ℝ) (K : Matrix J T ℝ)
    (link : G*S=C) (gain : K*D=S*Fᵀ) :
    (G*K)*D=C*Fᵀ := by
  rw [Matrix.mul_assoc,gain,← Matrix.mul_assoc,link]

/-- The two Gaussian residual covariances agree with the RTS recursion.
    P is the current filtered covariance. The next smoothed covariance
    is S - K D Kᵀ and the current smoothed covariance is on the left. -/
theorem futureCov (P : Matrix I I ℝ) (S : Matrix J J ℝ) (D : Matrix T T ℝ)
    (G : Matrix I J ℝ) (K : Matrix J T ℝ) :
    P-(G*K)*D*(G*K)ᵀ = P+G*((S-K*D*Kᵀ)-S)*Gᵀ := by
  simp only [transpose_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

/-- Expand the affine conditional mean at the filtered current state. -/
theorem futureMean (m : I → ℝ) (prior : J → ℝ) (G : Matrix I J ℝ)
    (K : Matrix J T ℝ) (e : T → ℝ) :
    m+G *ᵥ ((prior+K *ᵥ e)-prior) = m+(G*K) *ᵥ e := by
  rw [add_sub_cancel_left,mulVec_mulVec]

variable [Fintype I]

/-- Observation row applied to a stacked state covariance. This
    identity includes the off-diagonal date blocks. -/
theorem stacked (P : Matrix I I ℝ) (H : Matrix J I ℝ) (a : J → ℝ) :
    a ⬝ᵥ ((H*P*Hᵀ) *ᵥ a) = (Hᵀ *ᵥ a) ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ a)) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,mulVec_transpose]

end
end TopicsLean.Kalman
