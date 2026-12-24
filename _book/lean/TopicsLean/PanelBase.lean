import Mathlib
-- Book 1, EconometricsLean/Panel.lean, lines 4–58.
open Finset MeasureTheory
namespace EconometricsGuide.Panel
variable {ι : Type*} [Fintype ι]

/-- Chapter 9. The part of the unit's SSR depending on a time-invariant
prediction is its squared mean residual weighted by the number of dates. -/
theorem collapseSSR (y : ι → ℝ) (fit : ℝ) (hn : (Fintype.card ι : ℝ) ≠ 0) :
    let m := (∑ t, y t) / Fintype.card ι
    (∑ t, (y t - fit)^2) =
    (∑ t, (y t - m)^2) + Fintype.card ι * (m - fit)^2 := by
  intro m
  have zero : ∑ t, (y t-m) = 0 := by
    simp [Finset.sum_sub_distrib, m, hn, mul_div_cancel₀, mul_div_assoc']
  have id (t : ι) : (y t-fit)^2 = (y t-m)^2 + (2*(m-fit))*(y t-m) + (m-fit)^2 := by ring
  simp_rw [id, Finset.sum_add_distrib, ← Finset.mul_sum, zero]
  simp

/-- Equations 4–6. For each unit and slope vector, the residual sum of
squares equals the within sum of squares plus a nonnegative intercept
penalty. The minimizing intercept is the mean residual. Apply the
identity on each unit's own nonempty set of observed dates. -/
theorem withinProfileSSR {T k : Type*} [Fintype T] [Nonempty T] [Fintype k]
    (X : Matrix T k ℝ) (y : T → ℝ) (b : k → ℝ) (α : ℝ) :
    let mean := fun f : T → ℝ => (∑ t, f t) / Fintype.card T
    let xbar := fun j => mean (fun t => X t j)
    let c := mean y - dotProduct xbar b
    (∑ t, (y t - dotProduct (X t) b - α)^2) =
      (∑ t, (y t - mean y - dotProduct (fun j => X t j - xbar j) b)^2) +
      Fintype.card T * (c - α)^2 := by
  intro mean xbar c
  have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have prediction : mean (fun t => dotProduct (X t) b) = dotProduct xbar b := by
    dsimp [mean, xbar, dotProduct]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    ring
  have center : mean (fun t => y t - dotProduct (X t) b) = c := by
    dsimp only [mean, c]
    rw [Finset.sum_sub_distrib, sub_div, ← prediction]
  have id := collapseSSR (fun t => y t - dotProduct (X t) b) α hn
  change _ = (∑ t, (y t - dotProduct (X t) b - mean (fun v => y v - dotProduct (X v) b))^2) +
    Fintype.card T * (mean (fun v => y v - dotProduct (X v) b) - α)^2 at id
  rw [center] at id
  rw [id]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have split : dotProduct (fun j => X t j - xbar j) b =
      dotProduct (X t) b - dotProduct xbar b := by
    simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [split]
  dsimp only [c]
  ring
end EconometricsGuide.Panel
