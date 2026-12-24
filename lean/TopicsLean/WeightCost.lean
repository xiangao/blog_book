import TopicsLean.OutcomeWeights
import TopicsLean.CellInference

namespace TopicsLean.WeightCost
open Finset EconometricsGuide.OLS Matrix
open scoped Matrix RealInnerProductSpace

/-- A balanced row in the design span reads the coefficient from any
    least-squares minimizer. -/
theorem read {I K : Type*} [Fintype I] [Fintype K] (Z : Matrix I K ℝ)
    (w y : I → ℝ) (b : K → ℝ) (k : K)
    (span : ∃ c, Z *ᵥ c = w) (balance : ∀ a, w ⬝ᵥ (Z *ᵥ a) = a k)
    (fit : ∀ a, ssr Z y b ≤ ssr Z y a) : b k = w ⬝ᵥ y := by
  obtain ⟨c,h⟩ := span
  have z := OutcomeWeights.orthogonal Z y b fit c
  rw [h,dotProduct_comm,dotProduct_sub,balance] at z
  exact (sub_eq_zero.mp z).symm

/-- The coefficient on treatment is column 1. X = 0,1,1,3. -/
def simple : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1,0,0; 1,0,1; 1,1,1; 1,1,3]

/-- Add D times (X - 5/4). Keeping the main X uncentered only
    changes the free intercept. -/
noncomputable def full : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0; 1,0,1,0; 1,1,1,-1/4; 1,1,3,7/4]

noncomputable def w : Fin 4 → ℝ := ![-1/5,-4/5,11/10,-1/10]
noncomputable def v : Fin 4 → ℝ := ![1/4,-5/4,7/8,1/8]

theorem additive (y : Fin 4 → ℝ) (b : Fin 3 → ℝ)
    (fit : ∀ a, ssr simple y b ≤ ssr simple y a) : b 1 = w ⬝ᵥ y := by
  apply read _ _ _ b _ _ _ fit
  · refine ⟨![-1/5,19/10,-3/5],?_⟩
    ext i; fin_cases i <;> norm_num [simple,w,mulVec,dotProduct,Fin.sum_univ_succ]
  · intro a
    simp [simple,w,mulVec,dotProduct,Fin.sum_univ_succ]
    ring

theorem interacted (y : Fin 4 → ℝ) (b : Fin 4 → ℝ)
    (fit : ∀ a, ssr full y b ≤ ssr full y a) : b 1 = v ⬝ᵥ y := by
  apply read _ _ _ b _ _ _ fit
  · refine ⟨![1/4,77/32,-3/2,9/8],?_⟩
    ext i; fin_cases i <;> norm_num [full,v,mulVec,dotProduct,Fin.sum_univ_succ]
  · intro a
    simp [full,v,mulVec,dotProduct,Fin.sum_univ_succ]
    ring

/-- With orthogonal unit-variance errors, these are the conditional
    variances of the two fits. The interaction can cost precision even
    when the simpler specification has the correct conditional mean. -/
theorem cost {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : Fin 4 → H)
    (orth : ∀ i j, i ≠ j → ⟪e i,e j⟫ = 0) (unit : ∀ i, ⟪e i,e i⟫ = 1) :
    ⟪∑ i, w i • e i, ∑ i, w i • e i⟫ = 19/10 ∧
    ⟪∑ i, v i • e i, ∑ i, v i • e i⟫ = 77/32 ∧ (19:ℝ)/10 < 77/32 := by
  rw [CellInference.sampling _ _ _ orth,CellInference.sampling _ _ _ orth]
  norm_num [unit,w,v,Fin.sum_univ_succ]

end TopicsLean.WeightCost
