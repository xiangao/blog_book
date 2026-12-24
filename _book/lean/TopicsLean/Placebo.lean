import Mathlib

namespace TopicsLean.Placebo
open Finset
variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- Chapter 18. Large statistics count against the null. Count the
    observed label and all ties. -/
noncomputable def rank (s : I → ℝ) (i : I) :=
  (univ.filter (fun j => s i ≤ s j)).card

theorem weakRank (s : I → ℝ) (k : ℕ) :
    (univ.filter (fun i => rank s i ≤ k)).card ≤ k := by
  let a := univ.filter (fun i => rank s i ≤ k)
  by_cases ha : a.Nonempty
  · obtain ⟨i,hi,low⟩ := exists_min_image a s ha
    have sub : a ⊆ univ.filter (fun j => s i ≤ s j) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, low j hj⟩
    exact (card_le_card sub).trans (mem_filter.mp hi).2
  · change a.card ≤ k
    rw [not_nonempty_iff_eq_empty.mp ha,card_empty]
    exact Nat.zero_le _

theorem sharpRank (s : I → ℝ) (i : I) (high : ∀ j, j ≠ i → s j < s i) :
    rank s i = 1 := by
  classical
  have eq : univ.filter (fun j => s i ≤ s j) = {i} := by
    ext j
    by_cases h : j=i
    · simp [h]
    · simp [h,not_le.mpr (high j h)]
  simp [rank,eq]

/-- A uniform label conditional on the complete score vector. -/
theorem uniform [Nonempty I] (s : I → ℝ) (k : ℕ) :
    (∑ i, if rank s i ≤ k then (1:ℝ) else 0) / Fintype.card I ≤
      (k:ℝ) / Fintype.card I := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [← sum_filter,sum_const, nsmul_eq_mul,mul_one] using
    (show ((univ.filter (fun i => rank s i ≤ k)).card : ℝ) ≤ k by
      exact_mod_cast weakRank s k)

/-- Alternatively a random vector of scores with exchangeable ranks.
    The only symmetry needed here is equal marginal rejection chance
    across labels. Dependence among the scores is unrestricted. -/
theorem exchangeable [Nonempty I] (s : Ω → I → ℝ) (q : Ω → ℝ)
    (mass : ∑ w, q w = 1) (pos : ∀ w, 0 ≤ q w) (k : ℕ) (p : ℝ)
    (symm : ∀ i, ∑ w, q w * (if rank (s w) i ≤ k then (1:ℝ) else 0) = p) :
    p ≤ (k:ℝ) / Fintype.card I := by
  have n : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ n).mpr
  calc
    p * Fintype.card I = ∑ i, ∑ w, q w *
        (if rank (s w) i ≤ k then (1:ℝ) else 0) := by simp only [symm,sum_const,card_univ,nsmul_eq_mul,mul_comm p]
    _ ≤ ∑ w, q w * k := by
      rw [sum_comm]
      refine sum_le_sum fun w _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right n).mp (uniform (s w) k)) (pos w)
    _ = k := by rw [← sum_mul,mass,one_mul]

/-- A common linear predictor is balanced whenever its components are.
    An unmatched factor can affect the post period alone. -/
theorem factorGap {J : Type*} [Fintype J] (w : I → ℝ) (x : I → J → ℝ)
    (m b : J → ℝ) (a : ℝ) (mass : ∑ i, w i = 1) :
    (a+dotProduct m b) - ∑ i, w i*(a+dotProduct (x i) b) =
      ∑ j, (m j-∑ i, w i*x i j)*b j := by
  simp only [dotProduct,mul_add,sum_add_distrib,← sum_mul,mass,one_mul,mul_sum,
    sub_mul,sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))]
  simp only [← mul_assoc,← sum_mul]
  ring

/-- No bound on post-period error follows from perfect pre-fit alone. -/
theorem preFit (b : ℝ) :
    ∃ x y : Bool → ℝ, x false = y false ∧ x true - y true = b := by
  exact ⟨fun t => if t then b else 0, fun _ => 0, by simp⟩

end TopicsLean.Placebo
