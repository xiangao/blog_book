import TopicsLean.BernoulliFit
import TopicsLean.CellFit

namespace TopicsLean.OneSE
open Finset Real Logit BernoulliFit CellFit

/-- Chapter 2. In each cell there are 20 trials. The true log odds are
    zero in every cell. One particular response sequence with these
    counts has probability (1/2)^80 under independent sampling. -/
def successes (c : Cell) : ℝ := if c = (true,true) then 19 else 10
noncomputable def fitted (c : Cell) := if c = (true,true) then log 19 else 0

theorem grouping (k t : ℝ) :
    k * loss 1 t + (20-k) * loss 0 t = 20 * loss (k/20) t := by
  unfold loss
  ring

theorem solution (w : Cell → ℝ) (h : fitted ≠ w) :
    (∑ c, (successes c * loss 1 (fitted c) + (20-successes c)*loss 0 (fitted c))) <
    (∑ c, (successes c * loss 1 (w c) + (20-successes c)*loss 0 (w c))) := by
  have eq (c : Cell) : prob (fitted c) = successes c/20 := by
    unfold prob fitted successes
    split <;> norm_num [exp_neg,exp_log]
  simp_rw [grouping,← mul_sum]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact stationary Set.univ (fun c => successes c/20) fitted
    (by intro z _; simp [eq]) w (Set.mem_univ _) h

/-- Sum the four cell logit variances, since each contrast sign squares
    to one. The interaction estimate misses the true zero by more than
    one model-based standard error. -/
theorem miss :
    0 < (1/2:ℝ)^80 ∧ gap fitted = log 19 ∧
    Real.sqrt (∑ c, 1 / (20 * density (fitted c))) < |gap fitted - 0| := by
  have g : gap fitted = log 19 := by simp [gap,fitted]
  have v : (∑ c, 1 / (20 * density (fitted c))) = 157/95 := by
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,fitted,density,prob,exp_neg,exp_log]
  have e : exp 1 < 3 := by linarith [exp_one_lt_d9]
  have h : 2 < log 19 := by
    rw [lt_log_iff_exp_lt (by norm_num),show (2:ℝ)=1+1 by norm_num, exp_add]
    nlinarith [exp_pos 1]
  refine ⟨by positivity,g,?_⟩
  rw [v,g,sub_zero,abs_of_pos (by linarith)]
  exact lt_trans (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 157/95)]) h

end TopicsLean.OneSE
