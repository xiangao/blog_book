import Mathlib

namespace TopicsLean.Frugal
open Finset
variable {X A Y : Type*}

/-- Chapter 42. At each action use a density ratio relative to the product
    of the baseline and interventional margins, on finite supports. -/
def joint (p : X → ℝ) (e : X → A → ℝ) (f : A → Y → ℝ)
    (c : X → A → Y → ℝ) (x : X) (a : A) (y : Y) :=
  p x * e x a * (f a y * c x a y)

variable (p : X → ℝ) (e : X → A → ℝ) (f : A → Y → ℝ) (c : X → A → Y → ℝ)

theorem valid (x : X) (a : A) (y : Y) (hp : 0 ≤ p x) (he : 0 ≤ e x a)
    (hf : 0 ≤ f a y) (hc : 0 ≤ c x a y) : 0 ≤ joint p e f c x a y := by
  unfold joint
  positivity

theorem past [Fintype Y] (x : X) (a : A) (h : ∑ y, f a y * c x a y = 1) :
    ∑ y, joint p e f c x a y = p x * e x a := by
  simp only [joint, ← mul_sum, h, mul_one]

theorem mass [Fintype X] [Fintype A] [Fintype Y] (hp : ∑ x, p x = 1) (he : ∀ x, ∑ a, e x a = 1)
    (h : ∀ x a, ∑ y, f a y * c x a y = 1) :
    ∑ x, ∑ a, ∑ y, joint p e f c x a y = 1 := by
  simp_rw [fun x a => past p e f c x a (h x a), ← mul_sum, he, mul_one]
  exact hp

theorem intervene [Fintype X] (a : A) (y : Y) (h : ∑ x, p x * c x a y = 1)
    (he : ∀ x, e x a ≠ 0) :
    ∑ x, joint p e f c x a y / e x a = f a y := by
  calc
    _ = ∑ x, p x * c x a y * f a y := by
      apply sum_congr rfl
      intro x _
      unfold joint
      field_simp [he x]
      ring
    _ = _ := by rw [← sum_mul,h,one_mul]

theorem construct [Fintype X] [Fintype Y] (k : X → A → Y → ℝ) (a : A)
    (hk : ∀ x, ∑ y, k x a y = 1) (hf : ∀ y, f a y ≠ 0)
    (hm : ∀ y, ∑ x, p x * k x a y = f a y) :
    (∀ x, ∑ y, f a y * (k x a y / f a y) = 1) ∧
    (∀ y, ∑ x, p x * (k x a y / f a y) = 1) := by
  constructor
  · intro x
    simp_rw [fun y => mul_div_cancel₀ (k x a y) (hf y)]
    exact hk x
  · intro y
    simp_rw [← mul_div_assoc, ← sum_div, hm, div_self (hf y)]

theorem coupling (u v t : ℝ) :
    (0 ≤ t ∧ 0 ≤ u-t ∧ 0 ≤ v-t ∧ 0 ≤ 1-u-v+t) ↔
    max 0 (u+v-1) ≤ t ∧ t ≤ min u v := by
  rw [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a,by linarith⟩,by constructor <;> linarith⟩
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨a, by linarith, by linarith, by linarith⟩

/-- Difference between selected and standardized outcome probabilities. -/
theorem selection [Fintype X] (a : A) (y : Y) (m : ℝ)
    (h : ∑ x, p x * c x a y = 1) :
    (∑ x, joint p e f c x a y) / m - f a y =
    ∑ x, p x * (e x a / m - 1) * (f a y * c x a y) := by
  calc
    _ = (∑ x, joint p e f c x a y) / m - (∑ x, p x * c x a y) * f a y := by
      rw [h, one_mul]
    _ = _ := by
      rw [sum_div, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      unfold joint
      ring

noncomputable def outcome (a b l u : ℝ) :=
  a + 2*b + l/2 + a*b + a*l/5 + 4*a*b*l/5 + u

theorem second (a l u : ℝ) :
    outcome a 1 l u - outcome a 0 l u = 2 + a + 4*a*l/5 := by
  unfold outcome
  ring

theorem average [Fintype X] (p a l u : X → ℝ) (hp : ∑ x, p x = 1) :
    ∑ x, p x * (outcome (a x) 1 (l x) (u x) - outcome (a x) 0 (l x) (u x)) =
    2 + ∑ x, p x * a x * (1 + 4*l x/5) := by
  conv_rhs => lhs; rw [← one_mul (2 : ℝ), ← hp, sum_mul]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [second]
  ring

end TopicsLean.Frugal
