import Mathlib

open Finset
namespace TopicsLean.JointScore

variable {I J : Type*} [Fintype I] [Fintype J]

/-- H is the unperturbed mean score evaluated along a differentiable
    fitted path. Perturb one observation's mass by t. V is that row's
    score (or its deviation from the mean for a normalized path).
    M is the Jacobian of the mean score at the fit. -/
theorem linearize (H V : J → ℝ → ℝ) (M : J → J → ℝ) (q v : J → ℝ)
    (der : ∀ j, HasDerivAt (H j) (∑ k, M j k * q k) 0)
    (row : ∀ j, HasDerivAt (V j) (v j) 0)
    (fit : ∀ j t, H j t + t * V j t = 0) :
    ∀ j, (∑ k, M j k * q k) + V j 0 = 0 := by
  intro j
  have h := (der j).add ((hasDerivAt_id' (0:ℝ)).mul (row j))
  have z : HasDerivAt (fun t => H j t + t * V j t) 0 0 := by
    simp_rw [fit]
    exact hasDerivAt_const _ _
  simpa using h.unique z

/-- One solve of the transposed system extracts a selected coefficient's
    response from any perturbed row. -/
theorem adjoint [DecidableEq J] (M : J → J → ℝ) (q v b : J → ℝ) (r : J)
    (eqs : ∀ j, (∑ k, M j k * q k) + v j = 0)
    (solve : ∀ k, (∑ j, b j * M j k) = if r = k then -1 else 0) :
    (∑ j, v j * b j) = q r := by
  have h (j) : v j * b j = -∑ k, (b j * M j k) * q k := by
    simp only [mul_assoc,← mul_sum]
    rw [show v j = -(∑ k, M j k * q k) by linarith [eqs j]]
    ring
  simp_rw [h]
  rw [sum_neg_distrib,sum_comm]
  simp [← sum_mul,solve,ite_mul]

/-- Empirical sandwich for that coordinate using unscaled row scores.
    N denotes sample size. -/
theorem covariance (v : I → J → ℝ) (b : J → ℝ) (N : ℝ) :
    (∑ i, ((∑ j, v i j * b j) / N)^2) =
      (∑ j, ∑ k, b j * (∑ i, v i j * v i k) * b k) / N^2 := by
  simp_rw [div_pow,← sum_div]
  congr 1
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- A nonzero first-stage contribution may increase or decrease the
    final sum of squared influences. -/
theorem change (h g : I → ℝ) :
    (∑ i, (h i + g i)^2) - (∑ i, (h i)^2) =
    (∑ i, (g i)^2) + 2 * ∑ i, h i*g i := by
  simp only [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Derivative of a normalized weighted mean with changing weights
    and changing responses. An averaging distribution is itself a fit. -/
theorem normalized (w x : I → ℝ → ℝ) (dw dx : I → ℝ)
    (hw : ∀ i, HasDerivAt (w i) (dw i) 0)
    (hx : ∀ i, HasDerivAt (x i) (dx i) 0)
    (pos : 0 < ∑ i, w i 0) :
    let m := (∑ i, w i 0 * x i 0) / ∑ i, w i 0
    HasDerivAt (fun t => (∑ i, w i t * x i t) / ∑ i, w i t)
      ((∑ i, (dw i * (x i 0-m) + w i 0 * dx i)) / ∑ i, w i 0) 0 := by
  intro m
  have n := HasDerivAt.sum (u := univ) (fun i _ => (hw i).mul (hx i))
  have d := HasDerivAt.sum (u := univ) (fun i _ => hw i)
  convert n.div d pos.ne' using 1
  dsimp [m]
  simp only [mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul]
  field_simp
  ring

end TopicsLean.JointScore
