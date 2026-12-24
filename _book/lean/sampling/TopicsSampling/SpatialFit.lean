module
public import TopicsSampling.MultilevelFit
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
open Matrix Finset
namespace TopicsSampling.Spatial
noncomputable section
variable {I J K L : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype L]

def proj (H : Matrix I J ℝ) := H*(Hᵀ*H)⁻¹*Hᵀ

theorem symmetric (H : Matrix I J ℝ) : (proj H)ᵀ = proj H := by
  simp [proj,transpose_mul,transpose_nonsing_inv,Matrix.mul_assoc]

theorem fixed {H : Matrix I J ℝ} (h : IsUnit (Hᵀ*H).det) : proj H*H = H := by
  rw [proj,Matrix.mul_assoc,Matrix.mul_assoc,nonsing_inv_mul _ h,Matrix.mul_one]

theorem projects {H : Matrix I J ℝ} (h : IsUnit (Hᵀ*H).det) : proj H*proj H = proj H := by
  conv => lhs; rhs; unfold proj
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,fixed h]
  rfl

theorem absorb {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
      {X : Matrix I M ℝ} {Y : Matrix I N ℝ} (p : IsUnit (Xᵀ*X).det)
      (D : Matrix M N ℝ) (e : X*D = Y) : proj X * proj Y = proj Y := by
    subst Y
    conv => lhs; rhs; unfold proj
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,fixed p]
    rfl

/-- Same span in both directions suffices. The number of columns
    before removing aliases plays no role in the projection. -/
theorem invariant {H : Matrix I J ℝ} {B : Matrix I K ℝ}
    (h : IsUnit (Hᵀ*H).det) (b : IsUnit (Bᵀ*B).det)
    (A : Matrix J K ℝ) (C : Matrix K J ℝ) (a : H*A = B) (c : B*C = H) :
    proj H = proj B := by
  have e := congrArg Matrix.transpose (absorb b C c)
  rw [transpose_mul,symmetric,symmetric] at e
  exact e.symm.trans (absorb h A a)

theorem duplicate (H : Matrix I J ℝ) (a b : J) (ne : a ≠ b)
    (same : ∀ i, H i a = H i b) : (Hᵀ*H).det = 0 := by
  apply det_zero_of_column_eq ne
  intro k
  simp only [Matrix.mul_apply,same]

omit [Fintype K] [DecidableEq K] in
theorem normal {H : Matrix I J ℝ} (h : IsUnit (Hᵀ*H).det) (Z : Matrix I K ℝ) :
    (proj H*Z)ᵀ*(proj H*Z)=(proj H*Z)ᵀ*Z := by
  rw [transpose_mul,symmetric,← Matrix.mul_assoc,Matrix.mul_assoc Zᵀ _ _,projects h]

theorem iv {H : Matrix I J ℝ} (h : IsUnit (Hᵀ*H).det) (Z : Matrix I K ℝ)
    (y : I → ℝ) (b : K → ℝ)
    (rank : IsUnit ((proj H*Z)ᵀ*(proj H*Z)).det) :
    (proj H*Z)ᵀ *ᵥ (y-Z *ᵥ b) = 0 ↔
    b = ((proj H*Z)ᵀ*(proj H*Z))⁻¹ *ᵥ ((proj H*Z)ᵀ *ᵥ y) := by
  rw [mulVec_sub,mulVec_mulVec,← normal h,sub_eq_zero]
  constructor
  · intro e
    rw [e,mulVec_mulVec,nonsing_inv_mul _ rank,one_mulVec]
  · intro e
    rw [e,mulVec_mulVec,mul_nonsing_inv _ rank,one_mulVec]

omit [DecidableEq K] in
/-- The directed distance kernel need not yield a symmetric matrix.
    Symmetrizing leaves every contrast variance unchanged. -/
theorem kernel (D : Matrix I K ℝ) (A : Matrix I I ℝ) (c : K → ℝ) :
    let V := Dᵀ*A*D
    c ⬝ᵥ ((Dᵀ*((1/2:ℝ) • (A+Aᵀ))*D) *ᵥ c) = c ⬝ᵥ (V *ᵥ c) := by
  intro V
  have t : c ⬝ᵥ (Vᵀ *ᵥ c) = c ⬝ᵥ (V *ᵥ c) := by
    rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,dotProduct_comm]
  have k : Dᵀ*Aᵀ*D = Vᵀ := by simp [V,transpose_mul,Matrix.mul_assoc]
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,k,
    smul_mulVec,add_mulVec,dotProduct_smul,dotProduct_add,t,smul_eq_mul]
  unfold V
  ring

/-- The two heteroskedasticity-robust moment equations have this form
    for A = offdiag(W'W) or the symmetric part of W. -/
theorem quadratic (A : Matrix I I ℝ) (s : Aᵀ = A) (u v : I → ℝ) (r : ℝ) :
    (u-r • v) ⬝ᵥ (A *ᵥ (u-r • v)) =
      u ⬝ᵥ (A *ᵥ u) - 2*r*(u ⬝ᵥ (A *ᵥ v)) + r^2*(v ⬝ᵥ (A *ᵥ v)) := by
  have e : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
    rw [dotProduct_mulVec,← mulVec_transpose,s,dotProduct_comm]
  rw [mulVec_sub,mulVec_smul,sub_dotProduct,smul_dotProduct,dotProduct_sub,
    dotProduct_sub,dotProduct_smul,dotProduct_smul,e]
  simp only [smul_eq_mul]
  ring

theorem centered (A : Matrix I I ℝ) (d : ∀ i, A i i = 0) (q : L → ℝ) (u : L → I → ℝ)
    (orth : ∀ i j, i ≠ j → ∑ k, q k*u k i*u k j = 0) :
    ∑ k, q k * (u k ⬝ᵥ (A *ᵥ u k)) = 0 := by
  simp only [mulVec,dotProduct,Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  by_cases e : i = j
  · simp [← e,d]
  calc
    _ = A i j * ∑ k, q k*u k i*u k j := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [orth i j e,mul_zero]

end
end TopicsSampling.Spatial
