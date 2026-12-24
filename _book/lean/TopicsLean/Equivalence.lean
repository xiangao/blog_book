import Mathlib

namespace TopicsLean.Equivalence
open Finset

/-- Chapter 49. Match the two tests and the interval on the same
    estimate, scale, degrees of freedom and upper critical value. -/
theorem tost (x l u s c : ℝ) (hs : 0 < s) :
    (c < (x-l)/s ∧ (x-u)/s < -c) ↔ l < x-c*s ∧ x+c*s < u := by
  rw [lt_div_iff₀ hs,div_lt_iff₀ hs]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem symmetric (x d s c : ℝ) (hs : 0 < s) :
    (c < (x-(-d))/s ∧ (x-d)/s < -c) ↔ |x|+c*s < d := by
  rw [tost x (-d) d s c hs,← lt_sub_iff_add_lt (a := |x|),abs_lt]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem touching (x d s c : ℝ) (hs : 0 < s) (h : |x|+c*s = d) :
    ¬ (c < (x-(-d))/s ∧ (x-d)/s < -c) := by
  rw [symmetric x d s c hs,h]
  exact lt_irrefl d

/-- Bound the probability of rejecting both tests by the rejection
    probability of whichever component null is true. -/
theorem size {I : Type*} (p : I → ℝ) (a b : Finset I) [DecidableEq I]
    (θ l u α : ℝ) (hp : ∀ i, 0 ≤ p i) (null : θ ≤ l ∨ u ≤ θ)
    (ha : θ ≤ l → ∑ i ∈ a, p i ≤ α) (hb : u ≤ θ → ∑ i ∈ b, p i ≤ α) :
    ∑ i ∈ a ∩ b, p i ≤ α := by
  rcases null with h|h
  · exact le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_left
      (fun i _ _ => hp i)) (ha h)
  · exact le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun i _ _ => hp i)) (hb h)

theorem both (x d s c k : ℝ) (hs : 0 < s) (sig : k < x/s)
    (inside : x+c*s < d) : (k+c)*s < d := by
  rw [lt_div_iff₀ hs] at sig
  linarith

theorem standardize (x d s : ℝ) (hs : 0 < s) :
    |x/s| < d/s ↔ |x| < d := by
  rw [abs_div,abs_of_pos hs,div_lt_div_iff_of_pos_right hs]

theorem commonNull (a b n : ℝ) (hn : n ≠ 0) :
    (a/n)/(b/n) = a/b := by rw [div_div_div_cancel_right₀ hn]

theorem odds (p a b : ℝ) (hp : 0 < p) (hu : p < 1) (ha : 0 < a) (hb : 0 < b) :
    let q := p*a/(p*a+(1-p)*b)
    q/(1-q) = (a/b)*(p/(1-p)) := by
  dsimp
  have ht : 0 < 1-p := by linarith
  have h : p*a+(1-p)*b ≠ 0 := by positivity
  rw [show 1-p*a/(p*a+(1-p)*b) = (1-p)*b/(p*a+(1-p)*b) by field_simp,
      div_div_div_cancel_right₀ h]
  field_simp
  ring

end TopicsLean.Equivalence
