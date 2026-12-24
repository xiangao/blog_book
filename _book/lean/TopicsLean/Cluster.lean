import TopicsLean.BlockFit

namespace TopicsLean.Cluster
open Finset

variable {I J G : Type*} [Fintype I] [Fintype J] [DecidableEq G]

def total (id : I → G) (s : I → ℝ) (g : G) :=
  ∑ i, if id i = g then s i else 0

theorem absent (id : I → G) (s : I → ℝ) (g : G) (h : ∀ i, id i ≠ g) :
    total id s g = 0 := by simp [total,h]

/-- Apply each equation's contrast and inverse cross product to its row
    scores. Pool by person after changing the sign of the second contrast. -/
theorem paired (p : I → G) (q : J → G) (s : I → ℝ) (t : J → ℝ) (g : G) :
    total (Sum.elim p q) (BlockFit.stack s (-t)) g = total p s g - total q t g := by
  unfold total
  rw [Fintype.sum_sum_type,sub_eq_add_neg,← sum_neg_distrib]
  simp [BlockFit.stack]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

variable [Fintype G]

theorem joint (p : I → G) (q : J → G) (s : I → ℝ) (t : J → ℝ) :
    ∑ g, total (Sum.elim p q) (BlockFit.stack s (-t)) g ^ 2 =
      (∑ g, total p s g ^ 2) + (∑ g, total q t g ^ 2) -
      2 * ∑ g, total p s g * total q t g := by
  simp only [paired]
  exact Chow.clusterContrast _ _

theorem disjointSamples (p : I → G) (q : J → G) (s : I → ℝ) (t : J → ℝ)
    (h : ∀ i j, p i ≠ q j) :
    ∑ g, total (Sum.elim p q) (BlockFit.stack s (-t)) g ^ 2 =
      (∑ g, total p s g ^ 2) + (∑ g, total q t g ^ 2) := by
  simp only [paired]
  apply Chow.disjoint
  intro g
  by_cases hg : ∃ i, p i = g
  · obtain ⟨i,rfl⟩ := hg
    exact Or.inr (absent q t _ fun j => (h i j).symm)
  exact Or.inl (absent p s _ (not_exists.mp hg))

/-- Uniform on four people. Both outcomes vary and have mean zero.
    The same person IDs permit zero, positive and negative covariances. -/
theorem examples :
    ∃ s t : Fin 4 → ℝ, (∑ i, s i) = 0 ∧ (∑ i, t i) = 0 ∧
      (∑ i, s i*t i) = 0 ∧ (∑ i, t i^2) = 4 ∧
      (∑ i, s i*s i) = 4 ∧ (∑ i, s i*(-s i)) = -4 := by
  refine ⟨![1,1,-1,-1],![1,-1,1,-1],?_⟩
  norm_num [Fin.sum_univ_succ]

/-- For three clusters, the entire covariance image is contained in the
    span of the first two score vectors if the fitted scores sum to zero. -/
theorem three {K : Type*} (s : Fin 3 → K → ℝ) (h : ∑ i, s i = 0)
    (w : Fin 3 → ℝ) :
    ∑ i, w i • s i = (w 0 - w 2) • s 0 + (w 1 - w 2) • s 1 := by
  rw [Fin.sum_univ_three] at h ⊢
  rw [show s 2 = -(s 0 + s 1) by exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)]
  simp only [smul_neg,smul_add,sub_smul]
  abel

/-- Intercept only. Cluster sizes (1,2,2), outcomes (u,0,0,0,0),
    and u equiprobable ±1. The corrected variance exceeds the true
    variance on both possible samples. -/
noncomputable def cr (u : ℝ) :=
  (3/2:ℝ) * ((u-u/5)^2 + (-2*u/5)^2 + (-2*u/5)^2) / 5^2

theorem upward :
    ((1/5 : ℝ) + (-1/5))/2 = 0 ∧
    ((1/5 : ℝ)^2 + (-1/5)^2)/2 = 1/25 ∧
    cr 1 = (6/25)^2 ∧ cr (-1) = (6/25)^2 ∧ (1/5:ℝ) < 6/25 := by
  norm_num [cr]

end TopicsLean.Cluster
