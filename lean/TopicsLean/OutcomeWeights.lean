import TopicsLean.OLSBase
import TopicsLean.Regression

namespace TopicsLean.OutcomeWeights
open Matrix EconometricsGuide.OLS Finset
open scoped Matrix
variable {I K : Type*} [Fintype I] [Fintype K]

/-- Chapter 4, equations 4–5. For an invertible cross product, each
    coefficient is a fixed row of the same matrix applied to the outcomes. -/
theorem inverse [DecidableEq K] (Z : Matrix I K ℝ) (y : I → ℝ) (b : K → ℝ)
    (rank : IsUnit (Zᵀ * Z).det) :
    (∀ a, ssr Z y b ≤ ssr Z y a) ↔ b = ((Zᵀ * Z)⁻¹ * Zᵀ) *ᵥ y := by
  rw [minimizesSSR_iff_normal,mulVec_mulVec,← mulVec_mulVec y]
  constructor
  · intro h
    rw [← h,mulVec_mulVec,Matrix.nonsing_inv_mul _ rank,one_mulVec]
  · intro h
    rw [h,mulVec_mulVec,Matrix.mul_nonsing_inv _ rank,one_mulVec]

theorem row [DecidableEq K] (Z : Matrix I K ℝ) (y : I → ℝ) (b : K → ℝ)
    (rank : IsUnit (Zᵀ * Z).det) (fit : ∀ a, ssr Z y b ≤ ssr Z y a) (k : K) :
    b k = ∑ i, ((Zᵀ * Z)⁻¹ * Zᵀ) k i * y i := by
  rw [(inverse _ _ _ rank).mp fit]
  rfl

def addD (X : Matrix I K ℝ) (d : I → ℝ) : Matrix I (Option K) ℝ :=
  fun i j => match j with
    | none => d i
    | some k => X i k

omit [Fintype I] in
theorem predict (X : Matrix I K ℝ) (d : I → ℝ) (b : Option K → ℝ) :
    addD X d *ᵥ b = b none • d + X *ᵥ (b ∘ some) := by
  funext i
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,addD,mul_comm]

theorem orthogonal (X : Matrix I K ℝ) (y : I → ℝ) (a : K → ℝ)
    (fit : ∀ c, ssr X y a ≤ ssr X y c) (u : K → ℝ) :
    (y-X *ᵥ a) ⬝ᵥ (X *ᵥ u) = 0 := by
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_sub,
    (minimizesSSR_iff_normal ..).mp fit,sub_self,zero_dotProduct]

/-- The auxiliary regression may have redundant controls. Only the
    treatment residual must be nonzero. Intercept in the control span. -/
theorem weights (X : Matrix I K ℝ) (d y : I → ℝ) (b : Option K → ℝ) (a : K → ℝ)
    (one : ∃ u, X *ᵥ u = fun _ => 1)
    (aux : ∀ c, ssr X d a ≤ ssr X d c)
    (fit : ∀ c, ssr (addD X d) y b ≤ ssr (addD X d) y c)
    (rank : ∑ i, ((d-X *ᵥ a) i)^2 ≠ 0) :
    let r := d-X *ᵥ a
    let w := fun i => r i / ∑ j, (r j)^2
    (∑ i, w i*y i) = b none ∧ (∑ i, w i) = 0 ∧
      (∑ i, w i*d i) = 1 ∧ (∑ i, w i*(1-d i)) = -1 ∧
      ∀ u : K → ℝ, ∑ i, w i*(X *ᵥ u) i = 0 := by
  intro r w
  obtain ⟨u,hu⟩ := one
  have h := orthogonal X d a aux
  have z : ∑ i, r i = 0 := by simpa [dotProduct,hu,r] using h u
  let e := fun i => y i - b none*d i - (X *ᵥ (b ∘ some)) i
  have norm : (addD X d)ᵀ *ᵥ e = 0 := by
    have eq : e = y - addD X d *ᵥ b := by
      rw [predict]
      funext i
      simp only [e,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_sub]
    rw [eq,mulVec_sub,(minimizesSSR_iff_normal ..).mp fit,sub_self]
  have co : Xᵀ *ᵥ e = 0 := funext fun k => congrFun norm (some k)
  have fe : (X *ᵥ a) ⬝ᵥ e = 0 := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,co,zero_dotProduct]
  obtain ⟨hy,hw,ht,hc⟩ := Regression.residualWeights d y (X *ᵥ a) (X *ᵥ (b ∘ some)) r
    (b none) (fun _ => rfl) z (h a) (h _) (congrFun norm none) fe rank
  refine ⟨hy,hw,ht,hc,fun v => ?_⟩
  simp only [w,div_mul_eq_mul_div,← sum_div]
  exact (congrArg (fun t : ℝ => t / ∑ j, (r j)^2) (h v)).trans (zero_div _)

theorem rawOutcome (X : Matrix I K ℝ) (d y : I → ℝ) (a c : K → ℝ)
    (aux : ∀ v, ssr X d a ≤ ssr X d v) :
    (d-X *ᵥ a) ⬝ᵥ (y-X *ᵥ c) = (d-X *ᵥ a) ⬝ᵥ y := by
  rw [dotProduct_sub,orthogonal X d a aux,sub_zero]

theorem covariance (r y : I → ℝ) (m n : ℝ) (hn : n ≠ 0) (sum : ∑ i, r i = 0) :
    ((∑ i, r i*(y i-m))/n)/((∑ i, r i^2)/n) = ∑ i, (r i/(∑ j, r j^2))*y i := by
  simp only [div_div_div_cancel_right₀ hn,mul_sub,sum_sub_distrib,← sum_mul,sum,zero_mul,
    sub_zero,div_mul_eq_mul_div,← sum_div]

end TopicsLean.OutcomeWeights
