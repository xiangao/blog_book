import TopicsLean.Panel
open Matrix Finset
open scoped Matrix
namespace TopicsLean.PanelBlocks
open Panel

variable {I J K N : Type*} [Fintype I] [Fintype N] {T : I → Type*}
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

noncomputable def deviations (x : ∀ i, Matrix (T i) J ℝ) : Matrix (Sigma T) J ℝ :=
  fun p j => x p.1 p.2 j - avg (fun t => x p.1 t j)
def constants (z : I → K → ℝ) (θ : I → ℝ) : Matrix (Sigma T) K ℝ :=
  fun p k => (1-θ p.1)*z p.1 k

theorem orthogonal (x : ∀ i, Matrix (T i) J ℝ) (z : I → K → ℝ) (θ : I → ℝ) :
    (deviations x)ᵀ * constants (T := T) z θ = 0 := by
  ext j k
  rw [mul_apply,Fintype.sum_sigma]
  exact sum_eq_zero fun i _ => Panel.orthogonal (fun t => x i t j) ((1-θ i)*z i k)

theorem gram (X : Matrix N J ℝ) (Z : Matrix N K ℝ) (h : Xᵀ*Z = 0) :
    (fromCols X Z)ᵀ * fromCols X Z = fromBlocks (Xᵀ*X) 0 0 (Zᵀ*Z) := by
  have h' : Zᵀ * X = 0 := by simpa using congrArg transpose h
  rw [transpose_fromCols,fromRows_mul_fromCols,h,h']

variable [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

theorem inverse (X : Matrix N J ℝ) (Z : Matrix N K ℝ) (h : Xᵀ*Z = 0)
    (a : IsUnit (Xᵀ*X).det) (b : IsUnit (Zᵀ*Z).det) :
    ((fromCols X Z)ᵀ * fromCols X Z)⁻¹ =
      fromBlocks (Xᵀ*X)⁻¹ 0 0 (Zᵀ*Z)⁻¹ := by
  rw [gram X Z h]
  apply inv_eq_right_inv
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    mul_nonsing_inv _ a, mul_nonsing_inv _ b, fromBlocks_one]

theorem conventional (X : Matrix N J ℝ) (Z : Matrix N K ℝ) (s : ℝ)
    (h : Xᵀ*Z = 0) (a : IsUnit (Xᵀ*X).det) (b : IsUnit (Zᵀ*Z).det) (j : J) (k : K) :
    (s • ((fromCols X Z)ᵀ * fromCols X Z)⁻¹) (Sum.inl j) (Sum.inr k) = 0 := by
  rw [inverse X Z h a b]
  simp

/-- Two two-date clusters, an orthogonal within regressor and a
    constant. The OLS residual is orthogonal to both. The product of
    the two cluster scores has nonzero sum. -/
theorem cluster :
    let x : Fin 2 → Fin 2 → ℝ := ![![1,-1],![1,-1]]
    let e : Fin 2 → Fin 2 → ℝ := ![![1,0],![-1,0]]
    (∀ i, ∑ t, x i t = 0) ∧ (∑ i, ∑ t, e i t) = 0 ∧
      (∑ i, ∑ t, x i t * e i t) = 0 ∧
      (∑ i, (∑ t, x i t * e i t)*(∑ t, e i t)) / (4*4) = 1/8 := by
  norm_num [Fin.sum_univ_two,Fin.forall_fin_two]

end TopicsLean.PanelBlocks
