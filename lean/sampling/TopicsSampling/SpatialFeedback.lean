module
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
open Matrix Finset Filter
open scoped Topology Matrix.Norms.Operator
namespace TopicsSampling.Spatial
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {W : Matrix I I ℝ}

theorem normBound (w : ∀ i j, 0 ≤ W i j) (r : ∀ i, ∑ j, W i j ≤ 1) : ‖W‖ ≤ 1 := by
  rw [linfty_opNorm_def]
  change (↑(univ.sup fun i => ∑ j, ‖W i j‖₊) : ℝ) ≤ ↑(1:NNReal)
  rw [NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i _
  rw [← NNReal.coe_le_coe,NNReal.coe_sum,NNReal.coe_one]
  simpa [Real.norm_eq_abs,abs_of_nonneg (w i _)] using r i

theorem series (w : ∀ i j, 0 ≤ W i j) (r : ∀ i, ∑ j, W i j ≤ 1)
    {l : ℝ} (h : |l| < 1) :
    IsUnit (1-l • W).det ∧ HasSum (fun n : ℕ => (l • W)^n) (1-l • W)⁻¹ := by
  have e : ‖l • W‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (normBound w r)) h
  refine ⟨(isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one e),?_⟩
  rw [nonsing_inv_eq_ringInverse,← geom_series_eq_inverse _ e]
  exact (summable_geometric_of_norm_lt_one e).hasSum

theorem walks {F : Matrix I I ℝ} (w : ∀ i j, 0 ≤ F i j) (n : ℕ) (i j : I) :
    0 ≤ (F^n) i j := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (w i k) (ih k)

/-- With positive feedback a return link of any finite length
    makes the diagonal of the lag multiplier strictly positive. -/
theorem returns (w : ∀ i j, 0 ≤ W i j) (r : ∀ i, ∑ j, W i j ≤ 1)
    {l : ℝ} (p : 0 < l) (h : l < 1) (i : I)
    (k : ℕ) (path : 0 < (W^(k+1)) i i) :
    0 < (W * (1-l • W)⁻¹) i i := by
  have s := (series w r (by rwa [abs_of_pos p] : |l| < 1)).2
  have e (n : ℕ) : W * (l • W)^n = l^n • W^(n+1) := by
    rw [smul_pow,Matrix.mul_smul,pow_succ']
  have a := s.mul_left W
  have t := (show Continuous (fun M : Matrix I I ℝ => M i i) by fun_prop).continuousAt.tendsto.comp a
  have y : HasSum (fun n : ℕ => l^n*(W^(n+1)) i i) ((W*(1-l • W)⁻¹) i i) := by
    simpa only [HasSum,Function.comp_def,Matrix.sum_apply,e,Matrix.smul_apply,smul_eq_mul] using t
  exact (mul_pos (pow_pos p k) path).trans_le
    (y.summable.le_tsum k (fun j _ => mul_nonneg (pow_nonneg p.le _) (walks w _ i i)) |>.trans_eq
      y.tsum_eq)

omit [DecidableEq I] in
theorem cross {J : Type*} [Fintype J] (q : J → ℝ) (u : J → I → ℝ)
    (M : Matrix I I ℝ) (i : I)
    (orth : ∀ j, j ≠ i → ∑ a, q a * u a j * u a i = 0) :
    ∑ a, q a * (M *ᵥ u a) i * u a i = M i i * ∑ a, q a * u a i * u a i := by
  simp only [mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  have e (j : I) : (∑ a, q a * (M i j * u a j) * u a i) =
      M i j * ∑ a, q a * u a j * u a i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [sum_eq_single i]
  · rw [mul_sum]
  · intro j _ ne; rw [orth j ne,mul_zero]
  · simp

end
end TopicsSampling.Spatial
