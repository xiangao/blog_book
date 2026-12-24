import TopicsLean.Logit
import TopicsLean.Rule

namespace TopicsLean.Rule
open TopicsLean.Logit Real

/-- Optimize both leaves for a given threshold. A and B are the sum of
    incremental rewards to the left and the sum for the whole branch. -/
theorem stump (A B : ℝ) :
    max 0 A + max 0 (B-A) = max (max 0 B) (max A (B-A)) := by
  rcases le_total A 0 with h|h <;> rcases le_total (B-A) 0 with k|k <;>
    simp only [max_def] <;> split_ifs <;> linarith

/-- A randomized choice between two actions cannot improve on the
    better one. This also applies to a root independent of the gains
    and the remaining signal variables. -/
theorem mixture (p a b u : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (ha : a ≤ u) (hb : b ≤ u) : p*a + (1-p)*b ≤ u := by
  nlinarith [mul_le_mul_of_nonneg_left ha hp,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq)]

theorem smoothGain (x z y : ℝ) :
    |(1/(1+exp ((x+y)/2))-1/2)-(1/(1+exp ((z+y)/2))-1/2)| ≤ |x-z|/8 := by
  have bound (v : ℝ) : ‖deriv prob v‖ ≤ (1:ℝ)/4 := by
    have a : 0 < prob v := by unfold prob; positivity
    have b : prob v ≤ 1 := inv_le_one_of_one_le₀ (by linarith [exp_pos (-v)])
    rw [(probabilityDerivative v).deriv,Real.norm_eq_abs,density,
      abs_of_nonneg (mul_nonneg a.le (sub_nonneg.mpr b))]
    nlinarith [sq_nonneg (prob v-1/2)]
  have d := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=prob) (fun v _ => (probabilityDerivative v).differentiableAt)
    (fun v _ => bound v) (convex_univ (𝕜:=ℝ) (E:=ℝ))
    (Set.mem_univ (-((z+y)/2))) (Set.mem_univ (-((x+y)/2)))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,show -((x+y)/2) - -((z+y)/2) = -((x-z)/2) by ring,
      abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at d
  simp only [prob,neg_neg] at d
  rw [sub_sub_sub_cancel_right,one_div,one_div]
  linarith

/-- Endpoint values L,R use the same two children as the interior root.
    The two pieces of the cell have masses a,b and their average changes
    in gain are u,v. The grid search dominates L and R separately. -/
theorem grid (a b u v L R w top h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (left : w-L = a*u) (right : R-w = b*v) (osc : u-v ≤ h/8)
    (lo : L ≤ top) (hi : R ≤ top) :
    w ≤ top + (a+b)*h/32 := by
  rcases (add_nonneg ha hb).eq_or_lt with e|e
  · have : a = 0 := by linarith
    rw [this,zero_mul] at left
    rw [← e,zero_mul,zero_div,add_zero]
    linarith
  apply le_of_mul_le_mul_left _ e
  have k := mul_le_mul_of_nonneg_left osc (mul_nonneg ha hb)
  have d := mul_nonneg (sq_nonneg (a-b)) hh
  have k₁ := mul_le_mul_of_nonneg_left lo hb
  have k₂ := mul_le_mul_of_nonneg_left hi ha
  linarith only [k,d,k₁,k₂,congrArg (b * ·) left,congrArg (a * ·) right]

/-- Unbiased fixed-rule estimates can select a worse action and overstate
    value on average. Equally likely samples give scores (0,1) and (0,-3). -/
theorem adapt :
    ((1:ℝ) + (-3))/2 = -1 ∧
    (max (0:ℝ) 1 + max 0 (-3))/2 = 1/2 ∧ ((-1:ℝ)+0)/2 < 0 := by
  norm_num

/-- A squared-error comparison can rank two plug-in decisions backwards. -/
theorem ranking :
    ((-1:ℝ)-1)^2 < (4-1:ℝ)^2 ∧ (-1:ℝ) < 0 ∧ (0:ℝ) < 4 ∧
      value (fun _ : Unit => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) 0 <
      value (fun _ : Unit => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) 0 := by
  norm_num [value]

end TopicsLean.Rule
