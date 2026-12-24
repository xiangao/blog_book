import TopicsLean.CRE
open Matrix Finset
namespace TopicsLean.CREWeights
open Panel CRE
variable {T : Type*} [Fintype T] [Nonempty T]

/-- One transformed cross product, either a design entry or a score.
    The between part has a single weight indexed by panel length. -/
theorem block (x e : T → ℝ) (q : ℝ) :
    (∑ t, (x t-q*avg x)*(e t-q*avg e)) =
    (∑ t, (x t-avg x)*e t) + (1-q)^2*(Fintype.card T * avg x * avg e) := by
  have eq (t) : (x t-q*avg x)*(e t-q*avg e) = (x t-avg x)*e t +
      (x t-avg x)*(-q*avg e) + (e t-avg e)*((1-q)*avg x) +
      (1-q)^2*avg x*avg e := by ring
  simp only [eq,sum_add_distrib,Panel.orthogonal,add_zero,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem weight (A E : ℝ) (a : 0 ≤ A) (e : 0 < E) :
    (1-θ T A E)^2 = E/(E+Fintype.card T*A) := by
  rw [θ,sub_sub_cancel,Real.sq_sqrt (by positivity)]

/-- Pooled score difference when the estimated transformation changes.
    All groups of the same size receive the same scalar multiplier. -/
theorem grouped {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
    (s : I → D) (within between : I → ℝ) (a b : D → ℝ) :
    (∑ i, (within i + a (s i)*between i)) - (∑ i, (within i + b (s i)*between i)) =
    ∑ j, (a j-b j) * ∑ i, if s i = j then between i else 0 := by
  simp only [mul_sum]
  rw [sum_comm (f := fun j i => (a j-b j)*(if s i=j then between i else 0)),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [mul_ite,sub_mul]

end TopicsLean.CREWeights
