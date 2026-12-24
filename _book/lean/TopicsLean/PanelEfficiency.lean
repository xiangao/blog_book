import TopicsLean.GLSBase

open Matrix
open scoped Matrix
namespace TopicsLean.PanelEfficiency
open EconometricsGuide.Efficiency

variable {N K J : Type*} [Fintype N] [Fintype K] [Fintype J] [DecidableEq N] [DecidableEq K]

/-- The design includes the intercept and invariant variables.
    F recovers the selected slopes C even when it cannot estimate
    all coefficients of D. A full left inverse is unnecessary. -/
theorem selected (D : Matrix N K ℝ) (S : Matrix N N ℝ) (C : Matrix J K ℝ)
    (F : Matrix J N ℝ) (unbiased : F*D = C)
    (hs : IsUnit S.det) (hg : IsUnit (Dᵀ*S⁻¹*D).det) (symm : Sᵀ = S)
    (pos : ∀ a, 0 ≤ a ⬝ᵥ (S *ᵥ a)) :
    let R := C * optimalMap D S
    let V := F*S*Fᵀ - R*S*Rᵀ
    R*D = C ∧ R*S*(F-R)ᵀ = 0 ∧ V = (F-R)*S*(F-R)ᵀ ∧
      ∀ a, 0 ≤ a ⬝ᵥ (V *ᵥ a) := by
  intro R V
  have rc : R*D = C := by unfold R; rw [Matrix.mul_assoc,optimalLeftInverse _ _ hg,Matrix.mul_one]
  have zero : (F-R)*D = 0 := by rw [Matrix.sub_mul,unbiased,rc,sub_self]
  have eq : R * S = C * ((Dᵀ*S⁻¹*D)⁻¹ * Dᵀ) := by
    simp only [R,optimalMap,Matrix.mul_assoc,nonsing_inv_mul _ hs,Matrix.mul_one]
  have cross : R*S*(F-R)ᵀ = 0 := by
    rw [eq,Matrix.mul_assoc,Matrix.mul_assoc,← transpose_mul,zero,transpose_zero,
      Matrix.mul_zero,Matrix.mul_zero]
  have rev : (F-R)*S*Rᵀ = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero,symm,← Matrix.mul_assoc]
      using congrArg transpose cross
  have gap : V = (F-R)*S*(F-R)ᵀ := by
    rw [Matrix.sub_mul,Matrix.sub_mul,sub_eq_zero] at rev
    rw [transpose_sub,Matrix.mul_sub,sub_eq_zero] at cross
    unfold V
    rw [Matrix.sub_mul,Matrix.sub_mul,transpose_sub,Matrix.mul_sub,Matrix.mul_sub,cross,rev]
    abel
  refine ⟨rc,cross,gap,fun a => ?_⟩
  rw [gap,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  exact pos _

/-- With one slope and a common nuisance block partialled out,
    restricted GLS equates the within and between coefficients.
    The precisions are the positive adjusted sums of squares. -/
theorem blend (b c u v r : ℝ) (hu : 0 < u) (hv : 0 < v) :
    let q := fun t => u*(t-b)^2 + v*(t-c)^2
    (∀ t, q r ≤ q t) ↔ r = (u*b+v*c)/(u+v) := by
  intro q
  let m := (u*b+v*c)/(u+v)
  have normal : m*(u+v) = u*b+v*c := div_mul_cancel₀ _ (by positivity)
  have eq (t : ℝ) : q t = q m + (u+v)*(t-m)^2 := by
    unfold q
    linear_combination 2*(t-m)*normal
  constructor
  · intro h
    have e := h m
    rw [eq r] at e
    by_contra ne
    exact (not_le.mpr (lt_add_of_pos_right _ (mul_pos (add_pos hu hv)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))))) e
  · intro h t
    rw [show r = m from h,eq t]
    exact le_add_of_nonneg_right (by positivity)

/-- Exact scalar Hausman identity with the same known variance model.
    It also holds for common plug-in weights and the corresponding
    model-based variances. -/
theorem equality (b c u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    let r := (u*b+v*c)/(u+v)
    0 < 1/u-1/(u+v) ∧
    (b-r)^2 / (1/u-1/(u+v)) = (c-b)^2 / (1/u+1/v) := by
  intro r
  have d : 1/u-1/(u+v) = v/(u*(u+v)) := by field_simp
  have s : 1/u+1/v = (u+v)/(u*v) := by field_simp; ring
  rw [d,s]
  refine ⟨by positivity,?_⟩
  unfold r
  field_simp
  ring

/-- With uncorrelated estimates of variances 1 and 9, using their
    unweighted mean can make Hausman covariance subtraction negative. -/
theorem wrongWeight :
    let vF : ℝ := 1
    let vB : ℝ := 9
    let vR := (vF+vB)/4
    vF-vR < 0 ∧ 0 < (vF+vB)/4 := by norm_num

end TopicsLean.PanelEfficiency
