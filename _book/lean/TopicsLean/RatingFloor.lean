import TopicsLean.Rating

namespace TopicsLean.Rating

def ss (xs : List ℕ) (m : ℝ) := (xs.map (fun x : ℕ => ((x:ℝ)+1-m)^2)).sum

/-- No integer lies strictly between two consecutive integers. -/
theorem gap (x k : ℕ) :
    0 ≤ ((x:ℝ)+1-k)*((x:ℝ)-k) := by
  rcases lt_or_ge x k with h|h
  · have a : (x:ℝ)+1 ≤ k := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have a : (k:ℝ) ≤ x := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

theorem floorAux (xs : List ℕ) (m : ℝ) (k : ℕ) :
    (xs.length:ℝ)*(m-k)*(k+1-m) +
    (2*k+1-2*m)*((xs.sum:ℝ)-xs.length*(m-1)) ≤ ss xs m := by
  unfold ss
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons,List.length_cons,List.map_cons,Nat.cast_add,Nat.cast_one]
    linarith only [gap x k,ih]

/-- With k the integer part of the mean, the variance is bounded
    below by the fractional part times its complement. -/
theorem floor (xs : List ℕ) (m : ℝ) (k : ℕ)
    (hm : (xs.length:ℝ)*(m-1) = xs.sum) :
    (xs.length:ℝ)*(m-k)*(k+1-m) ≤ ss xs m := by
  simpa [hm] using floorAux xs m k

theorem window (xs : List ℕ) (m : ℝ) (k : ℕ)
    (hm : (xs.length:ℝ)*(m-1) = xs.sum) (h : ∀ i ∈ xs, i ≤ 6) (n : 1 < xs.length) :
    (xs.length:ℝ)/(xs.length-1)*(m-k)*(k+1-m) ≤ ss xs m/(xs.length-1) ∧
    ss xs m/(xs.length-1) ≤
      ((xs.length:ℝ)*(m-1)*(7-m)-loss (xs.sum%6))/(xs.length-1) := by
  have hn : 0 < (xs.length:ℝ)-1 := sub_pos.mpr (by exact_mod_cast n)
  constructor
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (floor xs m k hm) hn.le
  · apply div_le_div_of_nonneg_right _ hn.le
    have b := minimal xs h
    have a := total xs m
    rw [← hm] at a
    unfold ss
    linarith only [a,b]

/-- Six ratings averaging 7/6. The sharp maximum and minimum coincide.
    The denominator-normalized values differ by a factor of seven. -/
theorem forced (xs : List ℕ) (n : xs.length = 6) (s : xs.sum = 1)
    (h : ∀ i ∈ xs, i ≤ 6) :
    let m : ℝ := 7/6
    let V := ss xs m / 6
    let B := (m-1)*(7-m)
    V = 5/36 ∧ V/B = 1/7 ∧ V/(B-loss (xs.sum%6)/6) = 1 := by
  have a := window xs (7/6) 1 (by norm_num [n,s]) h (by omega)
  rw [n,s] at a
  norm_num [loss] at a
  have b : ss xs (7/6) = 5/6 := by linarith
  norm_num [b,s,loss]

theorem zero (xs : List ℕ) (m : ℝ) :
    ss xs m = 0 ↔ ∀ i ∈ xs, (i:ℝ)+1=m := by
  unfold ss
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h : 0 ≤ (xs.map (fun x : ℕ => ((x:ℝ)+1-m)^2)).sum := by
      apply List.sum_nonneg
      intro y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      exact sq_nonneg _
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons,
      add_eq_zero_iff_of_nonneg (sq_nonneg _) h, ih, sq_eq_zero_iff,sub_eq_zero]

end TopicsLean.Rating
