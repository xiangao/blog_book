import TopicsLean.Forest

namespace TopicsLean.Forest
open Finset
noncomputable section

/-- Equal inclusion probabilities and k distinct columns imply k/p. -/
theorem inclusion {I A : Type*} [Fintype I] [Fintype A] [Nonempty I]
    (q : A → ℝ) (hit : A → I → ℝ) (prob k : ℝ)
    (total : ∑ a, q a = 1) (count : ∀ a, ∑ i, hit a i = k)
    (equal : ∀ i, ∑ a, q a * hit a i = prob) :
    prob = k / Fintype.card I := by
  rw [eq_div_iff (by positivity : (Fintype.card I : ℝ) ≠ 0),mul_comm]
  calc
    _ = ∑ i, ∑ a, q a * hit a i := by simp [equal]
    _ = k := by rw [sum_comm];simp [← mul_sum,count,← sum_mul,total]

/-- Sum over a Poisson count clipped to 1,...,p, with p=n+1.
    The last mass is the entire tail starting at p. -/
theorem capped (n : ℕ) (q : ℕ → ℝ) (m tail : ℝ)
    (recurrence : ∀ i : ℕ, (↑i+1 : ℝ)*q (i+1) = m*q i) :
    (∑ k ∈ range (n+1), (max 1 (k:ℝ))*q k) + (n+1:ℝ)*tail =
      q 0 + m*(∑ i ∈ range n, q i) + (n+1:ℝ)*tail := by
  have e (i : ℕ) : max 1 ((i+1:ℕ):ℝ)*q (i+1) = m*q i := by
    rw [Nat.cast_add,Nat.cast_one,max_eq_right (by simp),recurrence]
  rw [sum_range_succ',mul_sum]
  simp only [e,Nat.cast_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1),one_mul]
  ring

theorem belowAll (n : ℕ) (hn : 0 < n) (q : ℕ → ℝ) (tail : ℝ)
    (pos : 0 < q 0) (nonneg : ∀ i, 0 ≤ q i)
    (total : (∑ i ∈ range (n+1), q i)+tail = 1) :
    ((∑ k ∈ range (n+1), (max 1 (k:ℝ))*q k) + (n+1:ℝ)*tail)/(n+1:ℝ) < 1 := by
  rw [div_lt_iff₀ (by positivity), one_mul]
  conv_rhs => rw [← mul_one ((n:ℝ)+1)]; rhs; rw [← total]
  rw [mul_add,mul_sum]
  apply add_lt_add_right
  apply sum_lt_sum
  · intro i hi
    apply mul_le_mul_of_nonneg_right _ (nonneg i)
    exact max_le (by simp) (by exact_mod_cast (mem_range.mp hi).le)
  · refine ⟨0,by simp,?_⟩
    apply mul_lt_mul_of_pos_right _ pos
    simp [hn]

end
end TopicsLean.Forest
