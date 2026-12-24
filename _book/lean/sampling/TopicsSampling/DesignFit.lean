module
public import TopicsSampling.DesignInfo

@[expose] public section
open Matrix Finset
namespace TopicsSampling.Design
noncomputable section

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]

def beta (X : Matrix J I ℝ) (y : J → ℝ) :=
  (Xᵀ*X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

def score (X : Matrix J I ℝ) (y : J → ℝ) (b : I → ℝ) :=
  Xᵀ *ᵥ (y - X *ᵥ b)

theorem individual {X : Matrix J I ℝ} (h : (Xᵀ*X).PosDef) (y : J → ℝ) :
    score X y (beta X y) = 0 := by
  unfold score beta
  rw [mulVec_sub,mulVec_mulVec _ Xᵀ, mulVec_mulVec, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr h.det_pos.ne'),one_mulVec,sub_self]

theorem difference {X : Matrix J I ℝ} (h : (Xᵀ*X).PosDef) (y : J → ℝ) (b : I → ℝ) :
    (Xᵀ*X)⁻¹ *ᵥ score X y b = beta X y - b := by
  unfold score beta
  rw [mulVec_sub,mulVec_sub,mulVec_mulVec b,mulVec_mulVec b,nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr h.det_pos.ne'),one_mulVec]

theorem common [Nonempty K] {X : Matrix J I ℝ} (h : (Xᵀ*X).PosDef)
    (y : K → J → ℝ) (b : I → ℝ) :
    (∑ i, score X (y i) b) = 0 ↔
    b = (Fintype.card K:ℝ)⁻¹ • ∑ i, beta X (y i) := by
  have p : (Fintype.card K:ℝ) ≠ 0 := by positivity
  have a := mulVec_injective_of_isUnit h.inv.isUnit
  rw [← a.eq_iff,mulVec_zero,mulVec_sum]
  simp_rw [difference h]
  rw [sum_sub_distrib,sum_const,card_univ,sub_eq_zero,← Nat.cast_smul_eq_nsmul ℝ,
    eq_inv_smul_iff₀ p,eq_comm]

/-- Meat is a sum over respondent scores. Divide the inverse of one
    respondent's Gram matrix by the respondent count on each side. -/
theorem sandwich {X : Matrix J I ℝ} (h : (Xᵀ*X).PosDef) (y : K → J → ℝ)
    (b : I → ℝ) :
    let B := (Fintype.card K:ℝ)⁻¹ • (Xᵀ*X)⁻¹
    let meat := ∑ i, vecMulVec (score X (y i) b) (score X (y i) b)
    B*meat*Bᵀ = ((Fintype.card K:ℝ)⁻¹)^2 • ∑ i,
      vecMulVec (beta X (y i)-b) (beta X (y i)-b) := by
  intro B meat
  unfold meat
  rw [Matrix.mul_sum, Matrix.sum_mul,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_vecMulVec,vecMulVec_mul,← mulVec_transpose,transpose_transpose]
  unfold B
  rw [smul_mulVec,difference h]
  ext j k
  simp [vecMulVec]
  ring

theorem adjusted {m n k S : ℝ} (hn : 1 < n) :
    (n/(n-1)*((m*n-1)/(m*n-k))) * ((n⁻¹)^2*S) =
      ((m*n-1)/(m*n-k)) * (S/(n-1)/n) := by
  have hn' : n ≠ 0 := by linarith
  rw [show n⁻¹^2 = n⁻¹*n⁻¹ by ring]
  field_simp

/-- Effect coding within each attribute, allowing different level sets. -/
theorem effects {A : K → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ∀ i, A i → ℝ) (b : ℝ) (x : ∀ i, A i) :
    let c := fun i => (∑ a, u i a) / Fintype.card (A i)
    (∀ i, ∑ a, (u i a-c i) = 0) ∧
      b + ∑ i, u i (x i) = (b + ∑ i, c i) + ∑ i, (u i (x i)-c i) := by
  intro c
  constructor
  · intro i
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ (by positivity),sub_self]
  · rw [sum_sub_distrib]; ring

end
end TopicsSampling.Design
