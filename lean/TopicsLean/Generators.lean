import Mathlib

namespace TopicsLean.Generators

/-- Chapter 43. With binary draws the energy loss uses absolute distance.
    The probabilities of outcome and model success are p and q. -/
noncomputable def risk (p q : ℝ) :=
  p * (1-q) + (1-p)*q - (q*(1-q) + (1-q)*q)/2

theorem excess (p q : ℝ) : risk p q - risk p p = (q-p)^2 := by
  unfold risk
  ring

theorem best (p q : ℝ) : risk p q ≤ risk p p ↔ q = p := by
  rw [← sub_nonpos, excess]
  constructor
  · intro h
    nlinarith [sq_nonneg (q-p)]
  · rintro rfl
    simp

/-- Two latent strata with equal mass. Their chances of treatment are
    one quarter and three quarters, respectively. -/
def cell (p : ℝ) (b : Bool) := if b then p else 1-p

noncomputable def observed (m : Bool → Bool → ℝ) (a y : Bool) :=
  (cell (1/4) a * cell (m false a) y + cell (3/4) a * cell (m true a) y)/2

noncomputable def effect (m : Bool → Bool → ℝ) :=
  ((m false true - m false false) + (m true true - m true false))/2

noncomputable def hidden (u a : Bool) : ℝ :=
  if u then (if a then 1/3 else 0) else (if a then 1 else 2/3)

theorem probabilities (u a : Bool) :
    hidden u a ∈ Set.Icc (0:ℝ) 1 ∧
    0 < cell (if u then 3/4 else 1/4) a := by
  cases u <;> cases a <;> norm_num [hidden,cell]

theorem indistinguishable (a y : Bool) :
    observed hidden a y = 1/4 ∧ observed (fun _ _ => 1/2) a y = 1/4 := by
  cases a <;> cases y <;> norm_num [observed, hidden, cell]

theorem unidentified :
    ¬∃ F : (Bool → Bool → ℝ) → ℝ, ∀ m : Bool → Bool → ℝ,
      (∀ u a, m u a ∈ Set.Icc (0:ℝ) 1) → F (observed m) = effect m := by
  rintro ⟨F,h⟩
  have he : observed hidden = observed (fun _ _ => 1/2) := by
    funext a y
    exact (indistinguishable a y).1.trans (indistinguishable a y).2.symm
  have ha := h hidden fun u a => (probabilities u a).1
  rw [he,h _ (by intro u a; norm_num)] at ha
  norm_num [effect,hidden] at ha

noncomputable def hit (x : ℝ) : ℝ := if 0 < x then 1 else 0

theorem window (s d : ℝ) (hd : 0 ≤ d) :
    hit (d+s) - hit s = if -d < s ∧ s ≤ 0 then 1 else 0 := by
  by_cases h : s ≤ 0
  · have he : 0 < d+s ↔ -d < s := by constructor <;> intro <;> linarith
    simp [hit,he,h,not_lt.mpr h]
  · simp [hit,h,show 0 < s by linarith,show 0 < d+s by linarith]

theorem linear (d u v : ℝ) : (d+u)-v = d ↔ u = v := by
  constructor <;> intro h <;> linarith

open Finset
theorem standardize {Z : Type*} [Fintype Z] (p u v : Z → ℝ) (d : ℝ)
    (hp : ∑ z, p z = 1) :
    ∑ z, p z * ((d+u z)-v z) = d + ∑ z, p z * (u z-v z) := by
  conv_rhs => lhs; rw [← one_mul d, ← hp, sum_mul]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  ring

end TopicsLean.Generators
