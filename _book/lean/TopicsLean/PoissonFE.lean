import Mathlib

namespace TopicsLean.PoissonFE
open Real

/-- Chapter 5. Holding the intercept and remaining index fixed. -/
theorem countSlope (a b x : ℝ) :
    HasDerivAt (fun t => exp (a + b*t)) (b * exp (a + b*x)) x := by
  simpa [mul_comm] using (((hasDerivAt_id' x).const_mul b).const_add a).exp

/-- Averaging over fixed weights on a finite distribution of unit effects. -/
theorem integratedSlope {I : Type*} [Fintype I] (q a : I → ℝ) (b x : ℝ) :
    HasDerivAt (fun t => ∑ i, q i * exp (a i + b*t))
      (b * ∑ i, q i * exp (a i + b*x)) x := by
  rw [Finset.mul_sum]
  have eq (i) : b * (q i * exp (a i + b*x)) = q i * (b * exp (a i + b*x)) := by ring
  simp only [eq]
  exact HasDerivAt.sum fun i _ => (countSlope (a i) b x).const_mul (q i)

/-- n is the group count and w the sum of exponentiated indices.
    A is the count-weighted sum of indices. Drop parameter-free terms. -/
noncomputable def logLik (A n w a : ℝ) := A + n*a - exp a*w

theorem expand {T : Type*} [Fintype T] (y η : T → ℝ) (a : ℝ) :
    (∑ t, (y t*(η t+a) - exp (a+η t))) =
    logLik (∑ t, y t*η t) (∑ t, y t) (∑ t, exp (η t)) a := by
  simp only [logLik, mul_add, exp_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

theorem fittedTotal (n w : ℝ) (hn : 0 < n) (hw : 0 < w) :
    exp (log (n/w))*w = n := by
  rw [exp_log (div_pos hn hw),div_mul_cancel₀ _ hw.ne']

/-- The maximum of the dummy likelihood equals the multinomial
    conditional objective A - n log w plus a constant depending only on n. -/
theorem profile (A n w : ℝ) (hn : 0 < n) (hw : 0 < w) :
    IsGreatest (Set.range (logLik A n w)) (A - n*log w + (n*log n-n)) := by
  let c := log (n/w)
  have hc : exp c*w = n := fittedTotal n w hn hw
  have value : logLik A n w c = A - n*log w + (n*log n-n) := by
    unfold logLik
    rw [hc,show c = log n - log w from log_div hn.ne' hw.ne']
    ring
  refine ⟨⟨c,value⟩,?_⟩
  rintro _ ⟨a,rfl⟩
  rw [← value]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (a-c)) hn.le
  have e : exp (a-c)*n = exp a*w := by
    calc
      _ = exp (a-c)*(exp c*w) := congrArg _ hc.symm
      _ = exp a*w := by rw [← mul_assoc, ← exp_add, sub_add_cancel]
  rw [e] at h
  unfold logLik
  rw [hc]
  linarith

/-- At zero total, decreasing the intercept improves the likelihood
    at every finite value. There is no finite maximizing intercept. -/
theorem allZero (w a : ℝ) (hw : 0 < w) :
    logLik 0 0 w a < logLik 0 0 w (a-1) := by
  simp only [logLik,zero_mul,add_zero,zero_sub,neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_right (exp_lt_exp.mpr (by linarith)) hw

/-- If unit totals agree, the sample average count slope can be
    obtained without storing the intercepts. Use the same denominator. -/
theorem countAverage {I T : Type*} [Fintype I] [Fintype T] (μ y : I → T → ℝ)
    (b N : ℝ) (h : ∀ i, ∑ t, μ i t = ∑ t, y i t) :
    (∑ i, ∑ t, b*μ i t) / N = b*((∑ i, ∑ t, y i t)/N) := by
  simp only [← Finset.mul_sum,h,mul_div_assoc]

/-- Correction to line 101 under the normal MGF formula. -/
theorem baseline :
    exp (1.05:ℝ) * exp (1/2) <
      exp (1.05 + (1 + 0.05^2*16 + 0.03^2*9)/2) := by
  rw [← exp_add,exp_lt_exp]; norm_num

end TopicsLean.PoissonFE
