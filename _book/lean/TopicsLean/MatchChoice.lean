import TopicsLean.LogOdds

namespace TopicsLean.MatchChoice
open Real Logit Finset

/-- Order on a scalar score is not enough to preserve absolute distances.
    A focal probability 4/5 between 2/3 and 12/13. -/
theorem reverse :
    |log 4 - log 2| < |log 4 - log 12| ∧
    |prob (log 4)-prob (log 12)| < |prob (log 4)-prob (log 2)| := by
  constructor
  · have h := Real.log_lt_log (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) < 4 by norm_num)
    have k := Real.log_lt_log (show (0:ℝ) < 4 by norm_num) (show (4:ℝ) < 12 by norm_num)
    rw [abs_of_pos (sub_pos.mpr h),abs_of_neg (sub_neg.mpr k),neg_sub,
        ← Real.log_div (by norm_num) (by norm_num),← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · norm_num [prob,Real.exp_neg,Real.exp_log,abs_div]

/-- CBPS targeting controls can use the probability of being a
    control. Reflecting both probabilities preserves every distance. -/
theorem reflect (a b : ℝ) : |(1-a)-(1-b)| = |a-b| := by
  rw [show (1-a)-(1-b) = -(a-b) by ring,abs_neg]

/-- With reuse allowed and no cross-row restrictions, a rowwise
    minimum also minimizes the total. This can fail without reuse. -/
theorem withReplacement {T C : Type*} [Fintype T] (cost : T → C → ℝ) (d : T → C)
    (closest : ∀ i j, cost i (d i) ≤ cost i j) (other : T → C) :
    (∑ i, cost i (d i)) ≤ ∑ i, cost i (other i) :=
  sum_le_sum fun i _ => closest i (other i)

/-- A minimum-distance assignment need not minimize imbalance in means.
    Focal values 0 and 10. Donors -2, 1, 9.5 and 12. -/
theorem bestDistance :
    let y : Fin 4 → ℝ := ![-2,1,19/2,12]
    (∀ i j, |0-y 1| + |10-y 2| ≤ |0-y i| + |10-y j|) ∧
      y 1 + y 2 ≠ 10 ∧ y 0 + y 3 = 10 := by
  intro y
  have y₂ : y 2 = 19/2 := rfl
  have y₃ : y 3 = 12 := rfl
  have h (i : Fin 4) : |0-y 1| ≤ |0-y i| := by fin_cases i <;> norm_num [y₂,y₃,y,abs_div]
  have k (j : Fin 4) : |10-y 2| ≤ |10-y j| := by fin_cases j <;> norm_num [y₂,y₃,y,abs_div]
  refine ⟨fun i j => add_le_add (h i) (k j),?_⟩
  norm_num [y₂,y₃,y,abs_div]

/-- A whitening factor L with LᵀL = S⁻¹ reduces
    Mahalanobis distance to Euclidean distance on transformed rows. -/
theorem whiten {K : Type*} [Fintype K] (z : K → ℝ)
    (L W : Matrix K K ℝ) (factor : L.transpose * L = W) :
    (L.mulVec z) ⬝ᵥ (L.mulVec z) = z ⬝ᵥ (W.mulVec z) := by
  rw [← factor,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec z,← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

/-- Target matching implies a pairwise bound by the triangle inequality.
    Matching the two groups to each other need not match a preset profile. -/
theorem profile (x y p ε : ℝ) (hx : |x-p| ≤ ε) (hy : |y-p| ≤ ε) : |x-y| ≤ 2*ε := by
  linarith [abs_sub_le x p y,abs_sub_comm y p]

theorem sameGap : |(1:ℝ)-1| = 0 ∧ |(1:ℝ)-0| > 1/2 := by norm_num

end TopicsLean.MatchChoice
