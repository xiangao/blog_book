import Mathlib

namespace TopicsLean.ListPower
open Finset Real
open scoped RealInnerProductSpace

/-- Chapter 45. Adding the sensitive item preserves the neutral responses. -/
theorem prevalence {I : Type*} [Fintype I] (p x s : I → ℝ) :
    ∑ i, p i * (x i + s i) - ∑ i, p i * x i = ∑ i, p i * s i := by
  simp_rw [mul_add,sum_add_distrib,add_sub_cancel_left]

theorem bernoulli (p : ℝ) :
    p * (1-p)^2 + (1-p) * (0-p)^2 = p*(1-p) ∧ p*(1-p) ≤ 1/4 := by
  constructor
  · ring
  · nlinarith [sq_nonneg (p-1/2)]

/-- Inner products are covariances of centered variables. Retain
    all ordered off-diagonal terms for the neutral list. -/
theorem neutral {I H : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : I → H) :
    ⟪∑ i, x i, ∑ i, x i⟫ = (∑ i, ⟪x i,x i⟫) +
       ∑ i, ∑ j ∈ univ.erase i, ⟪x i,x j⟫ := by
  rw [sum_inner,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [inner_sum,← add_sum_erase _ (fun j => ⟪x i,x j⟫) (mem_univ i)]

theorem variance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x s c : H) (hx : ⟪x,c⟫ = 0) (hs : ⟪s,c⟫ = 0) :
    ⟪x+s-c,x+s-c⟫ = ⟪x,x⟫ + ⟪s,s⟫ + 2*⟪x,s⟫ + ⟪c,c⟫ := by
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_comm x c,real_inner_comm s c,real_inner_comm x s,hx,hs]
  ring

theorem totalScale (n v s : ℝ) :
    v/n + (v+s)/n = (4*v+2*s)/(2*n) := by ring

/-- Invert the normal power index. z is the lower alpha quantile.
    q is the target power quantile, n is the size of each arm. -/
theorem threshold (n δ a b z q : ℝ) (hn : 0 ≤ n)
    (hd : 0 < δ) (hb : 0 < b) (h : 0 ≤ q*b-z*a) :
    q ≤ (δ * √(2*n) + z*a)/b ↔ ((q*b-z*a)/δ)^2 / 2 ≤ n := by
  have h1 : 0 ≤ (q*b-z*a)/δ := div_nonneg h hd.le
  have h2 : 0 ≤ √(2*n) := sqrt_nonneg _
  rw [le_div_iff₀ hb,← sub_le_iff_le_add,mul_comm δ,← div_le_iff₀ hd,
      ← sq_le_sq₀ h1 h2,Real.sq_sqrt (by positivity)]
  constructor <;> intro <;> linarith

theorem equalAllocation (n : ℕ) (δ a b z q : ℝ)
    (hd : 0 < δ) (hb : 0 < b) (h : 0 ≤ q*b-z*a) :
    q ≤ (δ * √(2*(n:ℝ)) + z*a)/b ↔ ⌈((q*b-z*a)/δ)^2 / 2⌉₊ ≤ n := by
  rw [threshold _ δ a b z q (by positivity) hd hb h, Nat.ceil_le]

theorem minimal (u : ℝ) (n : ℕ) (h : u ≤ (n:ℝ)) :
    2 * ⌈u⌉₊ ≤ 2 * n := Nat.mul_le_mul_left _ (Nat.ceil_le.mpr h)

end TopicsLean.ListPower
