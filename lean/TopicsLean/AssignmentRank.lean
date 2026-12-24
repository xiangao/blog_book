import TopicsLean.Placebo

namespace TopicsLean.Placebo
open Finset
noncomputable section

variable {I : Type*} [Fintype I]

/-- Exact randomization inference with a specified assignment mass.
    The entire score vector stays fixed under the sharp null. -/
def tail (s p : I → ℝ) (i : I) := ∑ j ∈ univ.filter (fun j => s i ≤ s j), p j

theorem valid (s p : I → ℝ) (a : ℝ) (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ univ.filter (fun i => tail s p i ≤ a), p i) ≤ a := by
  let A := univ.filter (fun i => tail s p i ≤ a)
  by_cases h : A.Nonempty
  · obtain ⟨i,hi,low⟩ := exists_min_image A s h
    have e : A ⊆ univ.filter (fun j => s i ≤ s j) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _, low j hj⟩
    exact (sum_le_sum_of_subset_of_nonneg e (fun j _ _ => hp j)).trans (mem_filter.mp hi).2
  · change (∑ i ∈ A, p i) ≤ a
    rwa [not_nonempty_iff_eq_empty.mp h,sum_empty]

theorem commonMass (s : I → ℝ) (i : I) :
    tail s (fun _ => 1/Fintype.card I) i = rank s i / (Fintype.card I : ℝ) := by
  simp [tail,rank,div_eq_mul_inv]

/-- A label with inclusion mass 3/4 is always the high one.
    Testing its unweighted rank at level 1/2 overrejects. -/
theorem unequalLabels :
    let s := fun i : Bool => if i then (1:ℝ) else 0
    let p := fun i : Bool => if i then (3:ℝ)/4 else 1/4
    rank s true = 1 ∧ tail s p true = 3/4 ∧ 1/2 < p true := by
  intro s p
  have e : univ.filter (fun j => s true ≤ s j) = {true} := by
    ext i
    cases i <;> norm_num [s]
  simp only [rank,tail,e]
  norm_num [p]

theorem scaleInvariant (pre post : I → ℝ) (c : ℝ) (hc : c ≠ 0) (i : I) :
    rank (fun j => (c^2*post j)/(c^2*pre j)) i = rank (fun j => post j/pre j) i := by
  simp [mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

theorem compare (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    a/x ≤ b/y ↔ a*y ≤ b*x := div_le_div_iff₀ hx hy

theorem smallerPost :
    (1:ℝ) < 4 ∧ (1:ℝ)/(1/10) > 4/2 := by norm_num

end
end TopicsLean.Placebo
