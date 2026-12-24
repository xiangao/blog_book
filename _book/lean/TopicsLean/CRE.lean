import TopicsLean.GLSBase
import TopicsLean.Panel
open Matrix Finset
open scoped Matrix
namespace TopicsLean.CRE
open Panel
variable {T K : Type*} [Fintype T] [Nonempty T]

/-- Equation 2 follows from the levels equation on the observed rows. -/
theorem within [Fintype K] (X : Matrix T K ℝ) (b : K → ℝ)
    (a v : ℝ) (e y : T → ℝ) (model : ∀ t, y t = a + X t ⬝ᵥ b + v + e t) (t : T) :
    y t - avg y =
      (fun j => X t j - avg (fun s => X s j)) ⬝ᵥ b + (e t-avg e) := by
  have n : (Fintype.card T : ℝ) ≠ 0 := by positivity
  have m : avg y = a + (fun j => avg (fun s => X s j)) ⬝ᵥ b + v + avg e := by
    simp only [avg,model,dotProduct,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    rw [sum_comm (f := fun s j => X s j * b j)]
    simp_rw [← sum_mul,div_mul_eq_mul_div]
    rw [← sum_div]
    field_simp
    ring
  rw [m,model]
  change _ = ((X t) - fun j => avg (fun s => X s j)) ⬝ᵥ b + _
  rw [sub_dotProduct]
  ring

noncomputable def θ (T : Type*) [Fintype T] (A E : ℝ) :=
  1-Real.sqrt (E/(E+Fintype.card T*A))

theorem rangeTheta (A E : ℝ) (ha : 0 ≤ A) (he : 0 < E) :
    0 ≤ θ T A E ∧ θ T A E < 1 := by
  have pos : 0 < E+Fintype.card T*A := by positivity
  have l : E / (E + Fintype.card T*A) ≤ 1 := (div_le_one pos).mpr
    (le_add_of_nonneg_right (by positivity))
  have r := Real.sqrt_le_sqrt l
  rw [Real.sqrt_one] at r
  exact ⟨sub_nonneg.mpr r,sub_lt_self _ (by positivity)⟩

variable [DecidableEq T]

omit [Nonempty T] in
/-- All columns including the intercept are transformed. -/
theorem transform (x : T → ℝ) (r : ℝ) (t : T) :
    (((1 : Matrix T T ℝ) - r • (Matrix.of fun _ _ => (Fintype.card T : ℝ)⁻¹)) *ᵥ x) t =
      x t - r * avg x := by
  rw [sub_mulVec,one_mulVec]
  simp [mulVec,dotProduct,avg,← mul_sum,div_eq_mul_inv]
  ring

/-- Quasi-demeaning by block is GLS up to a common scale. -/
theorem precision (A E : ℝ) (ha : 0 ≤ A) (he : 0 < E) :
    let P : Matrix T T ℝ := fun _ _ => (Fintype.card T : ℝ)⁻¹
    let W := 1 - θ T A E • P
    let V := E • (1 : Matrix T T ℝ) + ((Fintype.card T : ℝ)*A) • P
    E⁻¹ • (Wᵀ * W) = V⁻¹ := by
  intro P W V
  have white : W*V*Wᵀ = E • (1 : Matrix T T ℝ) :=
    EconometricsGuide.Panel.randomEffectsGLS A E ha he
  have left : (E⁻¹ • (Wᵀ*W))*V = 1 := by
    have h : W*(V*(E⁻¹ • Wᵀ)) = 1 := by
      rw [← Matrix.mul_assoc,Matrix.mul_smul,white,smul_smul,inv_mul_cancel₀ he.ne',one_smul]
    have h' := mul_eq_one_comm.mp h
    rw [Matrix.mul_assoc,Matrix.smul_mul] at h'
    exact mul_eq_one_comm.mp h'
  exact Matrix.inv_eq_left_inv left |>.symm

omit [DecidableEq T] in
/-- After partialling out the means, all cluster scores use the same
    deviation columns. The unit-specific shift in residuals cancels. -/
theorem unitScore (x e : T → ℝ) (r c : ℝ) :
    ∑ t, ((x t-r*avg x)-(1-r)*avg x) * (e t-c) =
    ∑ t, (x t-avg x)*(e t-avg e) := by
  have eq (t) : (x t-r*avg x)-(1-r)*avg x = x t-avg x := by ring
  simp only [eq,mul_sub,sum_sub_distrib,Panel.orthogonal]

/-- A change of units can change an unweighted sum of means even when
    the fitted index is identical. All vectors in this example have
    mean zero, so the signs of the cross products are covariance signs. -/
theorem index :
    let x : Fin 4 → ℝ := ![1,1,-1,-1]
    let y : Fin 4 → ℝ := ![1,-1,1,-1]
    let z := x-y
    (∑ i, z i) = 0 ∧ (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
    z ⬝ᵥ (x+y) = 0 ∧ z ⬝ᵥ ((2:ℝ) • x+y) = 4 ∧
    (1/2:ℝ) • ((2:ℝ) • x) - y = z ∧ z ⬝ᵥ z = 8 := by
  norm_num [dotProduct,Fin.sum_univ_succ,smul_smul]

end TopicsLean.CRE
