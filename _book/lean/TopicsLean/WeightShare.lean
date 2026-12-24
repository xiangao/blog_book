import TopicsLean.ArmLaw

namespace TopicsLean.WeightShare
open Finset ArmLaw

noncomputable def w (r v₁ v₀ : ℝ) := (1-r)*v₀ / (r*v₁+(1-r)*v₀)

/-- Exact error in the reversed-share approximation. -/
theorem error (r v₁ v₀ : ℝ) (h : 0 < r*v₁+(1-r)*v₀) :
    w r v₁ v₀ - (1-r) = r*(1-r)*(v₀-v₁) / (r*v₁+(1-r)*v₀) := by
  unfold w
  field_simp
  ring

theorem reversal (r v₁ v₀ : ℝ) (lo : 0 < r) (hi : r < 1) (h : 0 < r*v₁+(1-r)*v₀) :
    w r v₁ v₀ = 1-r ↔ v₀ = v₁ := by
  rw [← sub_eq_zero,error _ _ _ h,div_eq_zero_iff]
  simp [lo.ne', (sub_pos.mpr hi).ne',h.ne',sub_eq_zero]

/-- Relative closeness controls the approximation. Absolute closeness
    when both variances are tiny gives no such uniform bound. -/
theorem accuracy (r v₁ v₀ t u ε : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1)
    (h : 0 < r*v₁+(1-r)*v₀)
    (close : |v₀-v₁| ≤ ε*(r*v₁+(1-r)*v₀)) :
    |(w r v₁ v₀*t+(1-w r v₁ v₀)*u) - ((1-r)*t+r*u)| ≤ ε/4*|t-u| := by
  have ep : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans close) h
  rw [show (w r v₁ v₀*t+(1-w r v₁ v₀)*u)-((1-r)*t+r*u) =
    (w r v₁ v₀-(1-r))*(t-u) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [error _ _ _ h,abs_div,abs_mul,abs_of_pos h,
    abs_of_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)),div_le_iff₀ h]
  calc
    _ ≤ r*(1-r)*(ε*(r*v₁+(1-r)*v₀)) :=
      mul_le_mul_of_nonneg_left close (mul_nonneg lo (sub_nonneg.mpr hi))
    _ ≤ 1/4*(ε*(r*v₁+(1-r)*v₀)) :=
      mul_le_mul_of_nonneg_right (StratumLaw.peak r).1 (mul_nonneg ep h.le)
    _ = _ := by ring

theorem change (r s a b c d : ℝ) (h : 0 < r*a+(1-r)*b) (k : 0 < s*c+(1-s)*d) :
    w s c d < w r a b ↔ r*(1-s)*a*d < s*(1-r)*b*c := by
  rw [w,w,div_lt_div_iff₀ k h]
  constructor <;> intro h' <;> linarith

theorem fixedVariances (r s a b : ℝ) (lo : 0 ≤ r) (hi : s ≤ 1)
    (order : r < s) (ha : 0 < a) (hb : 0 < b) : w s a b < w r a b := by
  have hr := add_pos_of_nonneg_of_pos (mul_nonneg lo ha.le)
    (mul_pos (sub_pos.mpr (order.trans_le hi)) hb)
  have hs := add_pos_of_pos_of_nonneg (mul_pos (lo.trans_lt order) ha)
    (mul_nonneg (sub_nonneg.mpr hi) hb.le)
  rw [change _ _ _ _ _ _ hr hs]
  linarith [mul_lt_mul_of_pos_right order (mul_pos ha hb)]

/-- Both examples use an intercept and a binary stratum regressor, so
    f is exactly p. Effects by stratum are 0 and 1. -/
noncomputable def diagnostics (q p : Fin 2 → ℝ) :=
  let r := avg q p
  let att := avg (treated q p r) ![0,1]
  let atu := avg (controls q p r) ![0,1]
  let v₁ := spread (treated q p r) p
  let v₀ := spread (controls q p r) p
  let b := w r v₁ v₀
  (r,v₁,v₀,b,att,atu,avg q ![0,1],b*att+(1-b)*atu)

theorem half :
    diagnostics ![1/3,2/3] ![1/10,7/10] =
      (1/2,14/625,54/625,27/34,14/15,2/5,2/3,14/17) := by
  norm_num [diagnostics,avg,spread,treated,controls,group,w,Fin.sum_univ_succ]

theorem fifth :
    diagnostics ![7/8,1/8] ![1/10,9/10] =
      (1/5,63/400,63/6400,1/5,9/16,1/64,1/8,1/8) := by
  norm_num [diagnostics,avg,spread,treated,controls,group,w,Fin.sum_univ_succ]

end TopicsLean.WeightShare
