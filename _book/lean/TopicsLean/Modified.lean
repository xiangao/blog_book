import Mathlib

namespace TopicsLean.Modified
open MeasureTheory Finset
open scoped Classical
variable {A L : Type*} [Fintype A] [Fintype L] [DecidableEq A]

/-- Chapter 35. Sum every preimage, including unchanged doses. -/
noncomputable def push (p : A → ℝ) (d : A → A) (y : A) :=
  ∑ x, if d x = y then p x else 0

theorem test (p : A → ℝ) (d : A → A) (g : A → ℝ) :
    ∑ y, push p d y * g y = ∑ x, p x * g (d x) := by
  simp only [push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem support (p : A → ℝ) (d : A → A)
    (feasible : ∀ x, p x ≠ 0 → p (d x) ≠ 0) (y : A) (hy : p y = 0) :
    push p d y = 0 := by
  apply sum_eq_zero
  intro x _
  split
  · next e => exact by_contra fun h => feasible x h (e.symm ▸ hy)
  · rfl

theorem reweight (p : A → ℝ) (d : A → A) (g : A → ℝ)
    (feasible : ∀ x, p x ≠ 0 → p (d x) ≠ 0) :
    ∑ y, p y * (push p d y / p y) * g y = ∑ x, p x * g (d x) := by
  rw [← test p d g]
  apply sum_congr rfl
  intro y _
  by_cases h : p y = 0
  · simp [support p d feasible y h,h]
  · rw [mul_div_cancel₀ _ h]

/-- Fix baseline. Draw the next covariate and the next natural dose
    using the first *modified* action. m is the terminal conditional
    response. The right side is the path sum in natural draws. -/
theorem recursion (p : A → ℝ) (q : A → L → ℝ) (r m : A → L → A → ℝ)
    (d : A → A) (e : A → L → A → A) :
    (∑ a, push p d a * ∑ l, q a l * ∑ b, push (r a l) (e a l) b * m a l b) =
    ∑ x, p x * ∑ l, q (d x) l *
      ∑ z, r (d x) l z * m (d x) l (e (d x) l z) := by
  simp_rw [test]

/-- Positive probability of each second action under each first action.
    The second action equals the first with probability 3/4. Set the
    first action to one and leave the second unchanged. Y equals A₂. -/
theorem replay :
    let p : Bool → ℝ := fun _ => 1/2
    let r : Bool → Bool → ℝ := fun a b => if a = b then 3/4 else 1/4
    (∑ x, p x * r true true) = 3/4 ∧ (∑ x, p x * r x true) = 1/2 := by
  norm_num [Fintype.sum_bool]

/-- Real doses. Shift on the measurable set S, stay put elsewhere.
    Move the integration variable on the shifted branch. -/
theorem branches (S : Set ℝ) (hs : MeasurableSet S) (s : ℝ) (f g : ℝ → ℝ)
    (hi : Integrable (fun x => f x * g (if x ∈ S then x+s else x))) :
    (∫ x, f x * g (if x ∈ S then x+s else x)) =
      (∫ y in (fun y => y - s) ⁻¹' S, f (y-s) * g y) +
      ∫ y in Sᶜ, f y * g y := by
  classical
  rw [← integral_add_compl hs hi]
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-s)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (-s)) (fun x => f x * g (x+s)) S
  simp only [← sub_eq_add_neg,sub_add_cancel] at h
  rw [h]
  congr 1
  · apply setIntegral_congr_fun hs
    intro x hx
    simp only [if_pos hx]
  · apply setIntegral_congr_fun hs.compl
    intro x hx
    simp only [if_neg hx]

/-- A cap places the whole upper tail on the boundary. A nonatomic
    reference there cannot dominate the modified law. -/
theorem cap (P : Measure ℝ) (c : ℝ) (atom : P {c} = 0)
    (tail : P (Set.Ici c) ≠ 0) :
    ¬ Measure.AbsolutelyContinuous (P.map (fun x => min x c)) P := by
  intro h
  apply tail
  have eq := h atom
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c)] at eq
  simpa [Set.preimage,Set.Ici] using eq

/-- At fixed baseline and second-period shock the assignment index
    cancels the first treatment exactly in this particular design. -/
theorem index (x a e : ℝ) :
    0.5 - 0.2*a + 0.5*(0.25*x+0.4*a+e) = 0.5 + 0.125*x + 0.5*e := by ring

theorem static (x e u : ℝ) :
    let y := fun a b : ℝ => b + (0.25*x + 0.4*a + e) + 0.5*a + u
    y 1 1 - y 0 0 = 1.9 := by dsimp; ring

/-- At natural treatment probabilities p and q, average independent
    keep/switch coins. The same q applies for either modified A₁. -/
theorem half (p q x e : ℝ) :
    let y := fun a b : ℝ => b + (0.25*x + 0.4*a + e) + 0.5*a
    (1-p/2)*((1-q/2)*y 0 0 + q/2*y 0 1) + p/2*((1-q/2)*y 1 0 + q/2*y 1 1) =
      0.25*x + e + 0.45*p + 0.5*q := by dsimp; ring

end TopicsLean.Modified
