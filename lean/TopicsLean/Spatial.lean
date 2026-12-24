import Mathlib

namespace TopicsLean.Spatial
open Matrix Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Chapter 41. The simultaneous system has one solution when its
    left-hand matrix is invertible. This also applies to the error equation. -/
theorem solve (A : Matrix I I ℝ) (h : IsUnit A.det) (x y : I → ℝ) :
    A *ᵥ y = x ↔ y = A⁻¹ *ᵥ x := by
  constructor
  · intro e
    rw [← e,mulVec_mulVec,nonsing_inv_mul _ h,one_mulVec]
  · intro e
    rw [e,mulVec_mulVec,mul_nonsing_inv _ h,one_mulVec]

/-- Same graph, parameters and shocks. Change one transformed covariate
    by a vector d. B contains both local and neighboring regressors. -/
theorem response (W : Matrix I I ℝ) (l β γ : ℝ)
    (h : IsUnit (1 - l • W).det) (d y z r : I → ℝ)
    (base : y = l • (W *ᵥ y) + r)
    (moved : z = l • (W *ᵥ z) + r + β • d + γ • (W *ᵥ d)) :
    z-y = ((1-l • W)⁻¹ * (β • (1 : Matrix I I ℝ) + γ • W)) *ᵥ d := by
  rw [← mulVec_mulVec,← solve _ h,sub_mulVec,one_mulVec,smul_mulVec_assoc,
    mulVec_sub,smul_sub,add_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,one_mulVec]
  exact sub_eq_iff_eq_add.mpr (by
    calc
      z-y = (l • (W *ᵥ z) + r + β • d + γ • (W *ᵥ d)) - (l • (W *ᵥ y)+r) :=
        congrArg₂ (· - ·) moved base
      _ = _ := by abel)

/-- The i,j entry gives the effect at i of a unit change at j. -/
theorem column (S : Matrix I I ℝ) (i j : I) :
    (S *ᵥ (fun k => if k=j then 1 else 0)) i = S i j := by
  simp [mulVec,dotProduct]

theorem split (S : Matrix I I ℝ) :
    (∑ i, ∑ j, S i j) = trace S + ∑ i, ∑ j ∈ univ.erase i, S i j := by
  rw [Matrix.trace,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [diag_apply,add_sum_erase _ _ (mem_univ i)]

/-- For a row-standardized graph without isolates the effect of raising
    the transformed regressor at every site has a scalar expression. -/
theorem total (W : Matrix I I ℝ) (l β γ : ℝ)
    (h : IsUnit (1 - l • W).det) (hl : l ≠ 1)
    (row : W *ᵥ (fun _ => 1) = fun _ => 1) :
    ((1-l • W)⁻¹ * (β • (1 : Matrix I I ℝ) + γ • W)) *ᵥ (fun _ => 1) =
      (fun _ => (β+γ)/(1-l)) := by
  rw [← mulVec_mulVec,eq_comm,← solve _ h,sub_mulVec,one_mulVec,smul_mulVec_assoc,
    add_mulVec,smul_mulVec_assoc,one_mulVec,smul_mulVec_assoc,row]
  have eq : (fun _ : I => (β+γ)/(1-l)) = ((β+γ)/(1-l)) • (fun _ : I => (1:ℝ)) := by
    ext; simp
  rw [eq,mulVec_smul,row]
  ext i
  simp
  field_simp [sub_ne_zero.mpr (Ne.symm hl)]
  ring

/-- Finite expansion with its remainder. Even when the inverse exists
    the last term cannot be dropped without convergence. -/
theorem expansion (F : Matrix I I ℝ) (h : IsUnit (1-F).det) (n : ℕ) :
    (1-F)⁻¹ = (∑ i ∈ range n, F^i) + F^n*(1-F)⁻¹ := by
  have eq : (∑ i ∈ range n, F^i)*(1-F) = 1-F^n := by
    rw [← neg_sub F, mul_neg, geom_sum_mul,neg_sub]
  have e := congrArg (fun x => x*(1-F)⁻¹) eq
  dsimp at e
  rw [Matrix.mul_assoc,mul_nonsing_inv _ h,Matrix.mul_one,sub_mul,Matrix.one_mul] at e
  exact (eq_sub_iff_add_eq.mp e).symm

theorem divergent :
    (1-(2:ℝ))*(-1) = 1 ∧ ¬ Summable (fun n : ℕ => (2:ℝ)^n) := by
  norm_num [summable_geometric_iff_norm_lt_one]

omit [DecidableEq I] in
/-- A symmetric idempotent projection yields the same normal matrix
    using Z or fitted Z on the right of fitted Z transpose. -/
theorem projected {K : Type*} (P : Matrix I I ℝ) (Z : Matrix I K ℝ)
    (sym : Pᵀ=P) (idem : P*P=P) :
    (P*Z)ᵀ*(P*Z)=(P*Z)ᵀ*Z := by
  rw [transpose_mul,sym,← Matrix.mul_assoc,Matrix.mul_assoc Zᵀ P P,idem]

/-- Acyclic neighbor dependence is a counterexample to universal
    endogeneity. y₂ is its own shock and enters the equation for y₁,
    with no reverse edge. The two shocks have zero cross moment. -/
theorem directed {J : Type*} [Fintype J] (p u v : J → ℝ) (l : ℝ)
    (orth : ∑ j, p j*u j*v j=0) :
    ∑ j, p j*((u j+l*v j)-l*v j)*v j=0 := by simpa using orth

end TopicsLean.Spatial
