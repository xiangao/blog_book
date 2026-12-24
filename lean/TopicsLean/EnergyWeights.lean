import Mathlib

namespace TopicsLean.EnergyWeights
open Finset
variable {I : Type*} [Fintype I]

def pair (D : I → I → ℝ) (u v : I → ℝ) :=
  ∑ i, ∑ j, u i * D i j * v j

def energy (D : I → I → ℝ) (u v : I → ℝ) :=
  2 * pair D u v - pair D u u - pair D v v

def negativeType (D : I → I → ℝ) :=
  ∀ h : I → ℝ, ∑ i, h i = 0 → pair D h h ≤ 0

theorem symmetric (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (u v : I → ℝ) : pair D u v = pair D v u := by
  unfold pair
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sym i j]
  ring

theorem signed (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (u v : I → ℝ) : energy D u v = -pair D (u-v) (u-v) := by
  have eq : pair D (u-v) (u-v) = pair D u u - pair D u v - (pair D v u - pair D v v) := by
    simp only [pair,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
    ring
  rw [energy,eq,symmetric D sym v u]
  ring

theorem nonnegative (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (neg : negativeType D) (u v : I → ℝ) (mass : ∑ i, u i = ∑ i, v i) :
    0 ≤ energy D u v := by
  rw [signed D sym]
  exact neg_nonneg.mpr (neg _ (by simp [sum_sub_distrib,mass]))

/-- The gradient of -x'Dx evaluated on row i. -/
def slope (D : I → I → ℝ) (x : I → ℝ) (i : I) := -2 * ∑ j, D i j * x j

theorem variation (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (x h : I → ℝ) : -pair D (x+h) (x+h) =
      -pair D x x + (∑ i, h i * slope D x i) - pair D h h := by
  have eq : pair D (x+h) (x+h) = pair D x x + pair D h x + (pair D x h + pair D h h) := by
    simp only [pair,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  have e : (∑ i, h i * slope D x i) = -2 * pair D h x := by
    simp only [slope,pair,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [eq,e,symmetric D sym x h]
  ring

/-- Fixed target p. Moving both distributions supplies the extra
    cross term in the improved ATE objective. -/
theorem tangent (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (neg : negativeType D) (x y h k : I → ℝ)
    (hh : ∑ i, h i = 0) (hk : ∑ i, k i = 0) :
    energy D x y + (∑ i, (h i - k i) * slope D (x-y) i) ≤ energy D (x+h) (y+k) := by
  rw [signed D sym,signed D sym,show x+h-(y+k) = (x-y)+(h-k) by abel,variation D sym]
  exact (le_sub_self_iff _).mpr (neg (h-k) (by simp [sum_sub_distrib,hh,hk]))

/-- Linear lower bound under a floor and fixed total mass. The
    right hand side uses only the gradient, floor and current weights. -/
theorem gap (x y lower g : I → ℝ) (μ : ℝ)
    (mass : ∑ i, x i = ∑ i, y i)
    (feasible : ∀ i, lower i ≤ y i) (grad : ∀ i, μ ≤ g i ∨ lower i = y i) :
    -(∑ i, (g i-μ)*(x i-lower i)) ≤ ∑ i, (y i-x i)*g i := by
  have z : ∑ i, (y i-x i)*μ = 0 := by rw [← sum_mul,sum_sub_distrib,mass,sub_self,zero_mul]
  rw [sum_neg_distrib.symm,← sub_zero (∑ i, (y i-x i)*g i),← z,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rcases grad i with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (feasible i))]
  rw [h]
  exact le_of_eq (by ring)

theorem ridge (x h : I → ℝ) (lam : ℝ) (pos : 0 ≤ lam) :
    (∑ i, lam/2 * (x i)^2) + (∑ i, h i * (lam*x i)) ≤ ∑ i, lam/2 * (x i+h i)^2 := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [mul_nonneg pos (sq_nonneg (h i))]

noncomputable def risk (D : I → I → ℝ) (lam : ℝ) (x y : I → ℝ) :=
  energy D x y + ∑ i, lam/2 * x i^2

/-- ATT minimizes penalized energy against fixed treated masses.
    A feasible point with zero calculated gap is a global minimizer. -/
theorem att (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (neg : negativeType D) (x y z lower : I → ℝ) (lam μ : ℝ) (pos : 0 ≤ lam)
    (mass : ∑ i, x i = ∑ i, z i) (feasible : ∀ i, lower i ≤ z i)
    (grad : ∀ i, μ ≤ slope D (x-y) i + lam*x i ∨ lower i = z i) :
    risk D lam x y - (∑ i, (slope D (x-y) i + lam*x i-μ)*(x i-lower i)) ≤
      risk D lam z y := by
  have a := tangent D sym neg x y (z-x) 0 (by simp [sum_sub_distrib,mass]) (by simp)
  have b := ridge x (z-x) lam pos
  have c := gap x z lower _ μ mass feasible grad
  simp only [Pi.sub_apply,Pi.zero_apply,sub_zero,add_sub_cancel,add_zero] at a b
  simp only [mul_add,sum_add_distrib] at c
  unfold risk
  linarith

/-- In the improved ATE objective both arms also approach the same
    fixed target. Their mutual distance couples the two gradients. -/
theorem ate (D : I → I → ℝ) (sym : ∀ i j, D i j = D j i)
    (neg : negativeType D) (x y h k p : I → ℝ) (lam : ℝ) (pos : 0 ≤ lam)
    (hh : ∑ i, h i = 0) (hk : ∑ i, k i = 0) :
    risk D lam x p + risk D lam y p + energy D x y +
      (∑ i, h i*(slope D (x-p) i + lam*x i + slope D (x-y) i)) +
      (∑ i, k i*(slope D (y-p) i + lam*y i - slope D (x-y) i)) ≤
    risk D lam (x+h) p + risk D lam (y+k) p + energy D (x+h) (y+k) := by
  have a := tangent D sym neg x p h 0 hh (by simp)
  have b := tangent D sym neg y p k 0 hk (by simp)
  have c := tangent D sym neg x y h k hh hk
  simp only [Pi.zero_apply,sub_zero,add_zero,sub_mul,sum_sub_distrib] at a b c
  simp only [risk,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,Pi.add_apply]
  linarith [ridge x h lam pos,ridge y k lam pos]

end TopicsLean.EnergyWeights
