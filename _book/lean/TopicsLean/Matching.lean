import TopicsLean.MatchBase

namespace TopicsLean.Matching
open Finset

/-- Equal means of X can leave even the mean of X² unbalanced.
    The distributions have disjoint supports. -/
theorem firstMoment :
    let x : Fin 2 → ℝ := ![-1,1]
    let z : Fin 2 → ℝ := ![-2,2]
    (∑ i, x i) = ∑ i, z i ∧ (∑ i, x i^2)/2 = 1 ∧
    (∑ i, z i^2)/2 = 4 ∧ (∀ i j, x i ≠ z j) := by
  intro x z
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [x,z,Fin.sum_univ_succ]
  · norm_num [x,Fin.sum_univ_succ]
  · norm_num [z,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [x,z]

/-- In the same example the empirical energy distance
    2 E|X-Z| - E|X-X'| - E|Z-Z'| is positive. -/
theorem energyDistance :
    let x : Fin 2 → ℝ := ![-1,1]
    let z : Fin 2 → ℝ := ![-2,2]
    (∑ i, ∑ j, (2*|x i-z j|-|x i-x j|-|z i-z j|))/4 = 1 := by
  norm_num [Fin.sum_univ_succ]

/-- Positive mass on a treatment-only feature value rules out exact
    balance for all functions, irrespective of the objective minimized. -/
theorem support {T C : Type*} [Fintype T] [Fintype C]
    {X : Type*} [DecidableEq X] (x : T → X) (z : C → X) (u : T → ℝ)
    (v : C → ℝ) (t : T) (pos : 0 < u t) (nonneg : ∀ i, 0 ≤ u i)
    (absent : ∀ j, z j ≠ x t) :
    ∃ f : X → ℝ, (∑ j, v j*f (z j)) < ∑ i, u i*f (x i) := by
  refine ⟨fun a => if a=x t then 1 else 0,?_⟩
  simp only [absent,if_false,mul_zero,sum_const_zero]
  apply sum_pos' _ ⟨t,mem_univ _,by simpa using pos⟩
  intro i _
  split <;> simp [nonneg]

/-- Chapter 13. Fractional donor assignments allow ties and multiple
    donors. Aggregating over recipients first yields each donor's mass. -/
theorem aggregate {T C : Type*} [Fintype T] [Fintype C]
    (a : T → C → ℝ) (u y : T → ℝ) (z : C → ℝ)
    (mass : ∀ i, ∑ j, a i j = 1) :
    let v := fun j => ∑ i, u i*a i j
    (∑ j, v j) = ∑ i, u i ∧
    (∑ i, u i*(y i-∑ j, a i j*z j)) = (∑ i, u i*y i) - ∑ j, v j*z j := by
  intro v
  constructor
  · unfold v
    rw [sum_comm]
    simp [← mul_sum,mass]
  · unfold v
    simp only [mul_sub,sum_sub_distrib,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm (f := fun i j => u i*(a i j*z j))]

/-- Two recipients processed in order. The first strictly prefers
    donor 1, but swapping the assignment lowers total distance. -/
theorem greedy :
    let cost (x z : ℝ) := |x-z|
    cost 4 3 < cost 4 6 ∧
    cost 4 6 + cost 0 3 < cost 4 3 + cost 0 6 := by norm_num

variable {T C J : Type*} [Fintype T] [Fintype C] [Fintype J]

/-- Chapter 13. A weighted regression intercept in the treated arm
    makes its target-averaged prediction equal the observed treated
    mean. Only the fitted control surface is then needed for ATT. -/
theorem standardized (u Y m₁ m₀ : T → ℝ)
    (fit : ∑ i, u i*(Y i-m₁ i) = 0) :
    ∑ i, u i*(m₁ i-m₀ i) = ∑ i, u i*(Y i-m₀ i) := by
  simp only [mul_sub,sum_sub_distrib,sub_eq_zero] at fit
  simp only [mul_sub,sum_sub_distrib,fit]

/-- Chapter 14. Regression-standardized ATT equals the simple weighted
    difference when the controls balance the regressors exactly and the
    arm-specific fits have intercepts. No outcome correctness is needed
    for equality of the sample statistics. -/
theorem exactATT (u : T → ℝ) (v : C → ℝ) (Y M : T → ℝ) (Z : C → ℝ)
    (x : T → J → ℝ) (z : C → J → ℝ) (a : ℝ) (b : J → ℝ)
    (mass : ∑ i, u i = ∑ j, v j)
    (bal : ∀ k, ∑ i, u i*x i k = ∑ j, v j*z j k)
    (treated : ∑ i, u i*(Y i-M i) = 0)
    (control : ∑ j, v j*(Z j-(a+∑ k, b k*z j k)) = 0) :
    ∑ i, u i*(M i-(a+∑ k, b k*x i k)) = (∑ i, u i*Y i)-(∑ j, v j*Z j) := by
  have h := CausalEconometrics.Matching.balanceAffineOutcome u v x z a b mass bal
  rw [standardized u Y M _ treated]
  simp only [mul_sub,sum_sub_distrib,sub_eq_zero] at control
  simp only [mul_sub,sum_sub_distrib,h,control]

/-- In a linear estimator, merging copies must precede the sum of
    squared cluster contributions. A reused donor links subclasses. -/
theorem donorVariance (a b v : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < v) :
    (a^2+b^2)*v < (a+b)^2*v := by
  apply mul_lt_mul_of_pos_right _ hs
  nlinarith [mul_pos ha hb]

end TopicsLean.Matching
