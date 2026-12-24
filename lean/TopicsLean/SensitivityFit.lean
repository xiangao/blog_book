import TopicsLean.Bias
import TopicsLean.PartialFit

namespace TopicsLean.SensitivityFit
open Finset Matrix
open scoped Matrix

variable {N : Type*} [Fintype N]

/-- All columns have already been residualized on the common controls. -/
noncomputable def remove (x y : N → ℝ) := y - ((x ⬝ᵥ y)/(x ⬝ᵥ x)) • x

theorem orthogonal (x y : N → ℝ) (h : 0 < x ⬝ᵥ x) :
    x ⬝ᵥ remove x y = 0 := by
  rw [remove,dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ h.ne',sub_self]

theorem cross (x y z : N → ℝ) (h : 0 < x ⬝ᵥ x) :
    remove x y ⬝ᵥ remove x z = y ⬝ᵥ z - (x ⬝ᵥ y)*(x ⬝ᵥ z)/(x ⬝ᵥ x) := by
  simp only [remove,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm y x]
  field_simp

theorem variance (x y : N → ℝ) (h : 0 < x ⬝ᵥ x) :
    remove x y ⬝ᵥ remove x y = y ⬝ᵥ y - (x ⬝ᵥ y)^2/(x ⬝ᵥ x) := by
  rw [cross _ _ _ h,sq]

theorem fraction (x y : N → ℝ) (h : 0 < x ⬝ᵥ x) (k : 0 < y ⬝ᵥ y) :
    1 - (remove x y ⬝ᵥ remove x y)/(y ⬝ᵥ y) = (x ⬝ᵥ y)^2 / ((x ⬝ᵥ x)*(y ⬝ᵥ y)) := by
  rw [variance _ _ h]
  field_simp
  ring

/-- The coefficient on the omitted feature is the slope after
    removing D. Both equations here follow from least squares. -/
theorem normal (D Y Z : N → ℝ) (f γ : ℝ) (hd : 0 < D ⬝ᵥ D)
    (d : D ⬝ᵥ (Y - f • D - γ • Z) = 0)
    (z : Z ⬝ᵥ (Y - f • D - γ • Z) = 0) :
    (D ⬝ᵥ D)*((D ⬝ᵥ Y)/(D ⬝ᵥ D)-f) = (D ⬝ᵥ Z)*γ ∧
    (remove D Z ⬝ᵥ remove D Z)*γ = remove D Z ⬝ᵥ remove D Y := by
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul] at d z
  rw [dotProduct_comm Z D] at z
  rw [variance _ _ hd,cross _ _ _ hd]
  constructor
  · rw [mul_sub,mul_div_cancel₀ _ hd.ne']
    linarith
  · field_simp
    nlinarith only [congrArg (fun x : ℝ => x*(D ⬝ᵥ D)) z,
      congrArg (fun x : ℝ => x*(D ⬝ᵥ Z)) d]

/-- The long residual equals the short residual after projecting
    off the residualized omitted covariate. -/
theorem residual (D Y Z : N → ℝ) (f γ : ℝ) (hd : 0 < D ⬝ᵥ D)
    (hz : 0 < remove D Z ⬝ᵥ remove D Z)
    (d : D ⬝ᵥ (Y - f • D - γ • Z) = 0)
    (z : Z ⬝ᵥ (Y - f • D - γ • Z) = 0) :
    Y - f • D - γ • Z = remove (remove D Z) (remove D Y) := by
  obtain ⟨a,b⟩ := normal D Y Z f γ hd d z
  have e : (D ⬝ᵥ Y)/(D ⬝ᵥ D)-f = γ*((D ⬝ᵥ Z)/(D ⬝ᵥ D)) := by
    rw [← mul_div_assoc,mul_comm γ,← a,mul_div_cancel_left₀ _ hd.ne']
  rw [remove,← b,mul_div_cancel_left₀ _ hz.ne']
  ext i
  simp only [remove,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [show (D ⬝ᵥ Y)/(D ⬝ᵥ D) = f + γ*((D ⬝ᵥ Z)/(D ⬝ᵥ D)) by linarith]
  ring

/-- Equation 3 from the columns and the two fitted equations. -/
theorem formula (D Y Z : N → ℝ) (f γ : ℝ) (hd : 0 < D ⬝ᵥ D) (hz : 0 < Z ⬝ᵥ Z)
    (hy : 0 < remove D Y ⬝ᵥ remove D Y) (hv : 0 < remove D Z ⬝ᵥ remove D Z)
    (d : D ⬝ᵥ (Y - f • D - γ • Z) = 0) (z : Z ⬝ᵥ (Y - f • D - γ • Z) = 0) :
    let e := remove D Y
    let v := remove D Z
    let a := 1 - (v ⬝ᵥ v)/(Z ⬝ᵥ Z)
    let b := 1 - (remove v e ⬝ᵥ remove v e)/(e ⬝ᵥ e)
    |(D ⬝ᵥ Y)/(D ⬝ᵥ D) - f| =
      Real.sqrt ((e ⬝ᵥ e)/(D ⬝ᵥ D)) * Real.sqrt (a*b/(1-a)) := by
  obtain ⟨p,q⟩ := normal D Y Z f γ hd d z
  dsimp only
  rw [fraction D Z hd hz,fraction _ _ hv hy]
  exact Bias.magnitude _ _ _ _ _ _ _ _ _ hd hz hy hv (variance D Z hd) p q

/-- A perfect residual outcome fit requires exactly the observed
    treatment partial R² to reach zero without crossing it. -/
theorem extreme (D Y : N → ℝ) (hd : 0 < D ⬝ᵥ D) (hy : 0 < Y ⬝ᵥ Y)
    (he : 0 < remove D Y ⬝ᵥ remove D Y) :
    let s := ((D ⬝ᵥ Y)/(D ⬝ᵥ D))^2 / ((remove D Y ⬝ᵥ remove D Y)/(D ⬝ᵥ D))
    s/(1+s) = 1-(remove D Y ⬝ᵥ remove D Y)/(Y ⬝ᵥ Y) := by
  intro s
  have den : 0 < 1+s := by unfold s; positivity
  rw [div_eq_iff den.ne']
  unfold s
  have j := variance D Y hd
  field_simp
  rw [j]
  field_simp
  ring

end TopicsLean.SensitivityFit
