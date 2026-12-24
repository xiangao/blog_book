import Mathlib

namespace TopicsLean.Interference
open Finset Matrix

/-- Chapter 44. The own group loses one possible treated neighbour. -/
theorem support (i j : ℕ) :
    (i+1 ≤ 2 ∧ j ≤ 3) ↔ i+3*j ∈ ({0,1,3,4,6,7,9,10} : Finset ℕ) ∧ i ≤ 1 := by
  simp only [mem_insert,mem_singleton]
  omega

theorem direct (r g h e : ℝ) :
    (2*r+(1+g/2+h/10)+e)-(r+e) = r+1+g/2+h/10 := by ring

variable {S : Type*} [Fintype S]

/-- Given covariates, own assignment is independent of the vector of
    other assignments. Any event in this vector can define exposure. -/
theorem factor (p : S → ℝ) (q : ℝ) (g : S → Bool) :
    ∑ s, (if g s then q*p s else 0) = q * ∑ s, (if g s then p s else 0) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp

omit [Fintype S] in
/-- Conditional mean recovery on an exposure event under consistency
    and equality of the event mean to the potential-outcome mean m. -/
theorem recover (p y : S → ℝ) (g : Finset S) (m : ℝ)
    (hp : 0 < ∑ s ∈ g, p s) (he : ∑ s ∈ g, p s * (y s - m) = 0) :
    (∑ s ∈ g, p s * y s) / (∑ s ∈ g, p s) = m := by
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul] at he
  rw [div_eq_iff hp.ne',mul_comm m]
  exact sub_eq_zero.mp he

/-- Normalized population augmentation. r is the ratio of true to fitted
    joint exposure probabilities. The normalization is arm-specific. -/
theorem drift (p r y m : S → ℝ) (d : ℝ)
    (h : ∑ s, p s * r s = d) (_hd : d ≠ 0) :
    (∑ s, p s * m s) + (∑ s, p s * r s * (y s - m s)) / (∑ s, p s * r s)
      - (∑ s, p s * y s) = ∑ s, p s * (1 - r s / d) * (m s - y s) := by
  rw [h,sum_div,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  ring

theorem robust (p r y m : S → ℝ) (d : ℝ)
    (h : ∑ s, p s * r s = d) (hd : d ≠ 0)
    (ok : m = y ∨ ∀ s, r s = d) :
    (∑ s, p s * m s) + (∑ s, p s * r s * (y s - m s)) / (∑ s, p s * r s)
      = (∑ s, p s * y s) := by
  rw [← sub_eq_zero,drift p r y m d h hd]
  rcases ok with rfl | hr
  · simp
  · simp [hr,div_self hd]

theorem translation (p r y m : S → ℝ) (k : ℝ) (hp : ∑ s, p s = 1)
    (hr : (∑ s, p s * r s) ≠ 0) :
    (∑ s, p s * (m s + k)) + (∑ s, p s * r s * (y s - (m s + k))) / (∑ s, p s * r s)
    = (∑ s, p s * m s) + (∑ s, p s * r s * (y s - m s)) / (∑ s, p s * r s) := by
  simp_rw [← sub_sub, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hp]
  field_simp [hr]
  ring

/-- The cluster square keeps cross-products instead of discarding them. -/
theorem cluster (u : S → ℝ) [DecidableEq S] :
    (∑ i, u i)^2 = (∑ i, (u i)^2) +
        ∑ i, ∑ j ∈ univ.erase i, u i * u j := by
  rw [sq,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,← add_sum_erase _ (fun j => u i * u j) (mem_univ i),sq]

omit [Fintype S] in
/-- Repetition within a cluster preserves any null direction of the
    cluster-level design. A square design with five distinct clusters
    and five cluster-level columns is already saturated when invertible. -/
theorem repeated {I K : Type*} [Fintype K] (x : S → K → ℝ) (v : K → ℝ)
    (h : ∀ s, ∑ k, x s k * v k = 0) (owner : I → S) :
    ∀ i, ∑ k, x (owner i) k * v k = 0 := fun i => h (owner i)

theorem saturated [DecidableEq S] (X : Matrix S S ℝ) (h : IsUnit X.det)
    (y : S → ℝ) : X *ᵥ (X⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]

/-- Second moment of the mean of centered cluster scores, assuming
    zero cross-cluster moments. No condition on rows within clusters. -/
theorem variance {C : Type*} [Fintype C] [DecidableEq C]
    (p : S → ℝ) (u : C → S → ℝ) (n : ℝ)
    (h : ∀ i j, i ≠ j → ∑ s, p s * (u i s * u j s) = 0) :
    ∑ s, p s * ((∑ i, u i s) / n)^2 =
      (∑ i, ∑ s, p s * (u i s)^2) / n^2 := by
  simp_rw [div_pow, ← mul_div_assoc, ← sum_div]
  congr 1
  simp_rw [fun s => cluster (fun i => u i s), mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun s i => p s * u i s ^ 2)]
  refine add_eq_left.mpr ?_
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  exact sum_eq_zero fun j hj => h i j (mem_erase.mp hj).1.symm

end TopicsLean.Interference
