module
public import TopicsSampling.DesignInfo

@[expose] public section
open Matrix Finset Real
namespace TopicsSampling.Design
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

theorem trials (X : Matrix J I ℝ) (h : (Xᵀ*X).PosDef) : Fintype.card I ≤ Fintype.card J := by
  rw [← rank_of_isUnit _ h.isUnit]
  exact (rank_mul_le_right _ _).trans X.rank_le_card_height

theorem replication {M : Matrix I I ℝ} (h : M.PosDef) (v : I → ℝ) :
    v ⬝ᵥ ((18 • M)⁻¹ *ᵥ v) = 3*(v ⬝ᵥ ((54 • M)⁻¹ *ᵥ v)) := by
  let := invertibleOfNonzero (by norm_num : (18:ℝ) ≠ 0)
  let := invertibleOfNonzero (by norm_num : (54:ℝ) ≠ 0)
  have d := isUnit_iff_ne_zero.mpr h.det_pos.ne'
  rw [show 18 • M = (18:ℝ) • M by norm_cast,show 54 • M = (54:ℝ) • M by norm_cast,
    inv_smul M _ d,inv_smul M _ d,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,invOf_eq_inv,invOf_eq_inv]
  ring

theorem diagInv {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℝ) (h : ∀ i, x i ≠ 0) :
    (diagonal x)⁻¹ = diagonal (fun i => (x i)⁻¹) := by
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  simp [h,mul_inv_cancel₀]

theorem equalDet :
    let A := diagonal ![(4:ℝ)/5,4/5]
    let B := diagonal ![(1:ℝ),16/25]
    A.PosDef ∧ B.PosDef ∧ A.det = B.det ∧
      A⁻¹ 0 0 > B⁻¹ 0 0 ∧ A⁻¹ 1 1 < B⁻¹ 1 1 := by
  intro A B
  have a : A.PosDef := posDef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  have b : B.PosDef := posDef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  refine ⟨a,b,?_⟩
  unfold A B
  rw [diagInv _ (by intro i; fin_cases i <;> norm_num),
    diagInv _ (by intro i; fin_cases i <;> norm_num)]
  norm_num [det_fin_two,diagonal_apply]

abbrev Tea := Fin 3 × Fin 3 × Fin 3 × Fin 2

theorem count : Fintype.card Tea = 54 := by simp [Tea]

theorem balanced (n : ℕ) (a : Fin 3 → ℕ) (b : Fin 2 → ℕ)
    (p : ∑ i, a i = n) (q : ∑ i, b i = n)
    (u : ∀ i, a i = a 0) (v : ∀ i, b i = b 0) : 6 ∣ n := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at p q
  have := u 1
  have := u 2
  have := v 1
  norm_num at *
  omega

def c (i : Fin 3) : ℝ := ![-1,1,0] i
def d (i : Fin 3) : ℝ := ![-1,-1,2] i
def e (i : Fin 2) : ℝ := ![-1,1] i

def row (x : Tea) : Fin 8 → ℝ :=
  ![1,c x.1,d x.1,c x.2.1,d x.2.1,c x.2.2.1,d x.2.2.1,e x.2.2.2]

def diagTea : Fin 8 → ℝ := ![1,2/3,2,2/3,2,2/3,2,1]
def full := diagonal diagTea

theorem fullRank : full.PosDef :=
  posDef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num [diagTea])

theorem hat (x : Tea) : leverage full (row x) = 8 := by
  have a (i : Fin 3) : c i * ((2/3:ℝ)⁻¹ * c i) + d i * ((2:ℝ)⁻¹ * d i) = 2 := by
    fin_cases i <;> norm_num [c,d]
  have b (i : Fin 2) : e i * e i = 1 := by fin_cases i <;> norm_num [e]
  rw [leverage,full,diagInv _ (by intro i; fin_cases i <;> norm_num [diagTea])]
  simp [dotProduct,mulVec_diagonal,Fin.sum_univ_succ,row,diagTea]
  linarith only [a x.1,a x.2.1,a x.2.2.1,b x.2.2.2]

theorem best {w : Tea → ℝ} (pos : ∀ j, 0 ≤ w j) (mass : ∑ j, w j = 1)
    (h : (info row w).PosDef) : (info row w).det ≤ full.det :=
  optimal fullRank h pos mass (by intro j; simp [hat])

end
end TopicsSampling.Design
