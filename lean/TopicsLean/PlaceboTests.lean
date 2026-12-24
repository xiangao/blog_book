import TopicsLean.Placebo

namespace TopicsLean.Placebo
open Finset
noncomputable section

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- Sum of marginal sizes. Dependence does not affect the expectation. -/
theorem expected (q : Ω → ℝ) (R : Ω → I → ℝ) (p : ℝ)
    (size : ∀ i, ∑ ω, q ω*R ω i = p) :
    (∑ ω, q ω*∑ i, R ω i) = Fintype.card I*p := by
  simp only [mul_sum]
  rw [sum_comm]
  simp [size]

theorem countBound (q : Ω → ℝ) (R : Ω → I → ℝ) (p k : ℝ)
    (nq : ∀ ω, 0 ≤ q ω) (nr : ∀ ω i, 0 ≤ R ω i)
    (size : ∀ i, ∑ ω, q ω*R ω i = p) (hk : 0 < k) :
    (∑ ω, q ω*(if k ≤ ∑ i, R ω i then (1:ℝ) else 0)) ≤ Fintype.card I*p/k := by
  rw [le_div_iff₀ hk,← expected q R p size,sum_mul]
  apply sum_le_sum
  intro ω _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (nq ω)
  split
  · simpa
  · simp [sum_nonneg (fun i _ => nr ω i)]

/-- Twenty equally likely states and twenty tests. In four states
    the corresponding block of five tests rejects. In the other
    states none reject. Alternatively reject one test per state. -/
def block (w i : Fin 20) : ℚ := if w.val = i.val / 5 then 1 else 0
def single (w i : Fin 20) : ℚ := if w = i then 1 else 0

theorem sameSizes :
    (∀ i, (∑ w, block w i)/20 = 1/20 ∧ (∑ w, single w i)/20 = 1/20) ∧
    (∑ w, if 5 ≤ ∑ i, block w i then (1:ℚ) else 0)/20 = 1/5 ∧
    (∑ w, if 5 ≤ ∑ i, single w i then (1:ℚ) else 0)/20 = 0 := by
  decide +kernel

theorem maxTest (q : Ω → ℝ) (R : Ω → I → ℝ) (p : ℝ)
    (nq : ∀ ω, 0 ≤ q ω) (nr : ∀ ω i, 0 ≤ R ω i)
    (size : ∀ i, ∑ ω, q ω*R ω i ≤ p) :
    (∑ ω, q ω*(if 1 ≤ ∑ i, R ω i then (1:ℝ) else 0)) ≤ Fintype.card I*p := by
  calc
    _ ≤ ∑ ω, q ω*∑ i, R ω i := by
      apply sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (nq ω)
      split
      · assumption
      · exact sum_nonneg fun i _ => nr ω i
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      simpa using sum_le_sum (s := univ) fun i _ => size i

end
end TopicsLean.Placebo
