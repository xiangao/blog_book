import Mathlib

namespace TopicsLean.WageGap
open Finset

/-- Chapter 16. Fitted mean wages by group. The regressions include
    an intercept so each group's mean residual vanishes. -/
theorem decomposition {J : Type*} [Fintype J] (m₁ m₀ b₁ b₀ : J → ℝ)
    (y₁ y₀ : ℝ) (fit₁ : y₁ = dotProduct m₁ b₁) (fit₀ : y₀ = dotProduct m₀ b₀) :
    y₁-y₀ = dotProduct (m₁-m₀) b₀ + dotProduct m₁ (b₁-b₀) ∧
    y₁-y₀ = dotProduct (m₁-m₀) b₁ + dotProduct m₀ (b₁-b₀) ∧
    dotProduct m₁ (b₁-b₀) - dotProduct m₀ (b₁-b₀) =
      dotProduct (m₁-m₀) (b₁-b₀) := by
  simp only [fit₁,fit₀,sub_dotProduct,dotProduct_sub]
  constructor
  · ring
  constructor <;> ring

theorem centerAt {I J : Type*} [Fintype I] [Fintype J] (q : I → ℝ)
    (x : I → J → ℝ) (m b : J → ℝ) (a : ℝ)
    (mass : ∑ i, q i = 1) (means : ∀ j, ∑ i, q i*x i j = m j) :
    ∑ i, q i*(a+dotProduct (x i) b) = a+dotProduct m b := by
  simp only [dotProduct,mul_add,sum_add_distrib,← sum_mul,mass,one_mul,mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc,← sum_mul,means]

/-- Reweighting strata with exposure-specific shares differs from
    fixing a common mediator level. Here d is the share at M=1. -/
theorem standardization (d e H L : ℝ) :
    (d*H+(1-d)*L) - (e*H+(1-e)*L) = (d-e)*(H-L) := by ring

/-- A and U are independent fair bits, Y(a,m)=U. Conditional on
    (A,U) in order 00,01,10,11 the chance of M=1 is .1,.5,.5,.9.
    All cells have overlap. Selecting either level of M gives a
    nonzero disparity although every intervention contrast is zero. -/
theorem collider :
    let y := fun (_a _m u : ℝ) => u
    let gap := fun (p q r s : ℝ) => s/(r+s)-q/(p+q)
    (∀ m u, y 1 m u-y 0 m u = 0) ∧
    gap 1 1 1 1 = 0 ∧ gap (1/10) (1/2) (1/2) (9/10) = -4/21 ∧
    gap (9/10) (1/2) (1/2) (1/10) = -4/21 := by
  norm_num

/-- The treated correction has the same denominator as its leading
    term. If T and C are the *unconditional* sample averages of
    D(Y-b) and (1-D)e/(1-e)(Y-b), compare the two normalizations. -/
theorem normalization (T C ρ : ℝ) (lo : 0 < ρ) (hi : ρ < 1) :
    T/ρ - C/(1-ρ) - (T-C)/ρ = C*(1-2*ρ)/(ρ*(1-ρ)) := by
  field_simp [lo.ne',(sub_pos.mpr hi).ne']
  ring

theorem coincide (T C ρ : ℝ) (lo : 0 < ρ) (hi : ρ < 1) :
    T/ρ-C/(1-ρ) = (T-C)/ρ ↔ C=0 ∨ ρ=1/2 := by
  rw [← sub_eq_zero,normalization T C ρ lo hi,div_eq_zero_iff,mul_eq_zero]
  have h : ρ*(1-ρ) ≠ 0 := (mul_pos lo (sub_pos.mpr hi)).ne'
  simp only [h,or_false]
  have : 1-2*ρ = 0 ↔ ρ=1/2 := by constructor <;> intro <;> linarith
  rw [this]

/-- True propensity 1/4, constant outcomes 1 in both arms and
    working control mean zero. The wrong denominator breaks robustness
    even with the exact propensity and no confounding. -/
theorem noEffect :
    let ρ : ℝ := 1/4
    let C := (1-ρ)*ρ/(1-ρ)
    (ρ-C)/ρ = 0 ∧ ρ/ρ-C/(1-ρ) = 2/3 := by norm_num

/-- Centering the numerator by the fitted target times D is required
    for the empirical influence values of a ratio. -/
theorem centeredRatio {I : Type*} [Fintype I] (s D : I → ℝ)
    (ρ τ : ℝ) (fit : ∑ i, s i = τ*∑ i, D i) :
    ∑ i, (s i-D i*τ)/ρ = 0 := by
  rw [← sum_div,sum_sub_distrib,← sum_mul,fit,mul_comm τ,sub_self,zero_div]

end TopicsLean.WageGap
