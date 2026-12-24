import TopicsLean.Matching

open Finset
namespace TopicsLean.DonorWeights

variable {T C : Type*} [Fintype T] [Fintype C]

omit [Fintype T] in
theorem splitTies [DecidableEq C] (s : Finset C) (hs : s.Nonempty) (y : C → ℝ) :
    let a := fun j => if j ∈ s then (1:ℝ) / s.card else 0
    (∑ j, a j) = 1 ∧ (∑ j, a j*y j) = (∑ j ∈ s, y j) / s.card := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  intro a
  simp only [a,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,← mul_sum]
  constructor <;> field_simp

omit [Fintype C] in
/-- For a single donor j, K^2-K' collects ordered pairs of different
    recipients drawing on j. Fractions can differ across recipients. -/

theorem pairs [DecidableEq T] (a : T → ℝ) :
    (∑ i, a i)^2 - ∑ i, a i ^ 2 =
      ∑ i, ∑ k ∈ univ.erase i, a i * a k := by
  rw [sq,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sq,← sum_erase_add _ _ (mem_univ i)]
  ring

/-- Difference between the control variance treating each donor as one
    independent unit and the variance treating its copies as independent.
    v is the vector of conditional variances. N is the treated count. -/
theorem reuse (a : T → C → ℝ) (v : C → ℝ) (N : ℝ) :
    (∑ j, ((∑ i, a i j)/N)^2 * v j) - (∑ i, ∑ j, (a i j/N)^2 * v j) =
      (∑ j, ((∑ i, a i j)^2 - ∑ i, (a i j)^2)*v j) / N^2 := by
  rw [sum_comm (f := fun i j => (a i j/N)^2 * v j),← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro j _
  simp_rw [div_pow,← sum_mul,← sum_div,div_eq_mul_inv]
  ring

omit [Fintype C] in
theorem reuseNonnegative [DecidableEq T] (a : T → ℝ) (h : ∀ i, 0 ≤ a i) :
    0 ≤ (∑ i, a i)^2 - ∑ i, (a i)^2 := by
  rw [pairs]
  exact sum_nonneg fun i _ => sum_nonneg fun k _ => mul_nonneg (h i) (h k)

end TopicsLean.DonorWeights
