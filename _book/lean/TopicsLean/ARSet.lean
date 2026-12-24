import TopicsLean.Bias

namespace TopicsLean.ARSet
open Finset Real

/-- With the same regressors, a linear combination of residual vectors
    still satisfies every normal equation. -/
theorem normal {N : Type*} [Fintype N] (x y d : N → ℝ) (t : ℝ)
    (hy : ∑ i, x i * y i = 0) (hd : ∑ i, x i * d i = 0) :
    ∑ i, x i * (y i-t*d i) = 0 := by
  simp only [mul_sub, mul_left_comm (x _) t, sum_sub_distrib, ← mul_sum, hy, hd, mul_zero, sub_zero]

/-- y,d are the two regression residuals. m is the common divisor
    df times the squared norm of the instrument residualized on X. -/
theorem variance {N : Type*} [Fintype N] (y d : N → ℝ) (t m : ℝ) :
    (∑ i, (y i-t*d i)^2)/m =
      (∑ i, (y i)^2)/m - 2*t*((∑ i, y i*d i)/m) + t^2*((∑ i, (d i)^2)/m) := by
  have p (i) : (y i-t*d i)^2 = (y i)^2-2*t*(y i*d i)+t^2*(d i)^2 := by ring
  simp only [p,sum_add_distrib,sum_sub_distrib,← mul_sum]
  ring

theorem ratio (R F t : ℝ) (hf : F ≠ 0) : R-t*F = 0 ↔ t = R/F := by
  rw [eq_div_iff hf, sub_eq_zero,eq_comm]

theorem test (b v k : ℝ) (hv : 0 < v) (hk : 0 ≤ k) :
    |b / sqrt v| ≤ k ↔ b^2 ≤ k^2*v := by
  rw [← sq_le_sq₀ (abs_nonneg _) hk,sq_abs,div_pow,sq_sqrt hv.le,div_le_iff₀ hv]

theorem atZero (R F V W C c : ℝ) (hv : 0 < V) (hc : 0 ≤ c) :
    (R-0*F)^2 ≤ c^2*(V-2*0*C+0^2*W) ↔ |R/sqrt V| ≤ c := by
  rw [test _ _ _ hv hc]
  norm_num

theorem firstStage (F W c : ℝ) (hw : 0 < W) (hc : 0 ≤ c) :
    F^2-c^2*W ≤ 0 ↔ |F/sqrt W| ≤ c := by
  rw [test _ _ _ hw hc, sub_nonpos]

theorem square (a b c t : ℝ) :
    4*a*(a*t^2+b*t+c) = (2*a*t+b)^2-(b^2-4*a*c) := by ring

theorem convex (a b c t : ℝ) (ha : 0 < a) :
    a*t^2+b*t+c ≤ 0 ↔ (2*a*t+b)^2 ≤ b^2-4*a*c := by
  rw [← sub_nonpos (a := (2*a*t+b)^2), ← square]
  rw [mul_nonpos_iff]; constructor
  · exact fun h => Or.inl ⟨by positivity,h⟩
  · rintro (h|h)
    · exact h.2
    · linarith [h.1]

theorem concave (a b c t : ℝ) (ha : a < 0) :
    a*t^2+b*t+c ≤ 0 ↔ b^2-4*a*c ≤ (2*a*t+b)^2 := by
  rw [← sub_nonneg (b := b^2-4*a*c), ← square]
  rw [mul_nonneg_iff]; constructor
  · exact fun h => Or.inr ⟨by linarith,h⟩
  · rintro (h|h)
    · linarith [h.1]
    · exact h.2

theorem outside (a b c t : ℝ) (ha : a < 0) (hd : 0 < b^2-4*a*c) :
    a*t^2+b*t+c ≤ 0 ↔
      t ≤ (-b+sqrt (b^2-4*a*c))/(2*a) ∨ (-b-sqrt (b^2-4*a*c))/(2*a) ≤ t := by
  have h : 2*a < 0 := by linarith
  rw [concave _ _ _ _ ha,le_div_iff_of_neg h,div_le_iff_of_neg h]
  have p := sq_sqrt hd.le
  constructor
  · intro q
    by_contra! z
    nlinarith [mul_pos (sub_pos.mpr z.1) (sub_pos.mpr z.2)]
  · rintro (u|u) <;> nlinarith [sqrt_nonneg (b^2-4*a*c)]

theorem flat (b c t : ℝ) :
    (0:ℝ)*t^2+b*t+c ≤ 0 ↔
      if 0 < b then t ≤ -c/b else if b < 0 then -c/b ≤ t else c ≤ 0 := by
  split
  · rename_i h; rw [le_div_iff₀ h];simp only [zero_mul,zero_add,mul_comm t];constructor <;> intro <;> linarith
  split
  · rename_i h; rw [div_le_iff_of_neg h];simp only [zero_mul,zero_add,mul_comm t];constructor <;> intro <;> linarith
  · have : b = 0 := by linarith
    simp [this]

end TopicsLean.ARSet
