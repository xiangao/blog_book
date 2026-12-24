import TopicsLean.BiasBase

namespace TopicsLean.Bias
open Finset CausalEconometrics.Sensitivity

/-- Chapter 15. The reduced and full treatment equations give the
    usual omitted-variable coefficient identity after removing X. -/
theorem slopes {I : Type*} [Fintype I] (D Y Z : I → ℝ) (b f γ : ℝ)
    (short : ∑ i, D i*(Y i-b*D i) = 0)
    (long : ∑ i, D i*(Y i-f*D i-γ*Z i) = 0) :
    (∑ i, D i^2)*(b-f) = (∑ i, D i*Z i)*γ := by
  have h (i) : D i*(Y i-f*D i-γ*Z i) - D i*(Y i-b*D i) =
      D i^2*(b-f)-D i*Z i*γ := by ring
  have eq := sum_congr (show (univ : Finset I) = univ from rfl) (fun i _ => h i)
  simp only [sum_sub_distrib,← sum_mul,short,long,sub_self] at eq
  exact sub_eq_zero.mp eq.symm

/-- Equation 3, unsquared. Use the same scale divisor in the two
    residual standard deviations. -/
theorem magnitude (d z c v y k b f γ : ℝ)
    (hd : 0 < d) (hz : 0 < z) (hy : 0 < y) (hv : 0 < v)
    (residual : v = z - c^2/d) (treatment : d*(b-f) = c*γ)
    (confounder : v*γ = k) :
    let rD := c^2/(d*z)
    let rY := k^2/(v*y)
    |b-f| = Real.sqrt (y/d) * Real.sqrt (rD*rY/(1-rD)) := by
  intro rD rY
  have h := omittedVariableBias d z c v y k b f γ hd hz hy hv residual treatment confounder
  rw [← Real.sqrt_mul (div_nonneg hy.le hd.le)]
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  rw [h]
  dsimp only [rD,rY]
  ring

/-- The robustness value for removing the estimate uses the
    t-statistic from the short homoscedastic model and its own df. -/
theorem normalizedSignal (d y b df : ℝ)
    (hd : 0 < d) (hy : 0 < y) (hf : 0 < df) :
    (b / Real.sqrt ((y/df)/d))^2 / df = b^2/(y/d) := by
  rw [div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- For signal² = 9/400, 10% on treatment alone is below the common
    threshold. Paired with 25% on the outcome it is sufficient. -/
theorem unequalExample :
    (1/10:ℝ)^2/(1-1/10) < 9/400 ∧
      (9/400:ℝ) < (1/10)*(1/4)/(1-1/10) := by norm_num

/-- With the instrument residualized against X, the coefficient of
    the instrument in the regression of Y-tD is RF - t FS. -/
theorem arCoefficient {I : Type*} [Fintype I] (Z Y D : I → ℝ) (t : ℝ) :
    (∑ i, Z i*(Y i-t*D i))/(∑ i, Z i^2) =
    (∑ i, Z i*Y i)/(∑ i, Z i^2) - t*((∑ i, Z i*D i)/(∑ i, Z i^2)) := by
  have h (i) : Z i*(Y i-t*D i) = Z i*Y i-t*(Z i*D i) := by ring
  simp only [h,sum_sub_distrib,← mul_sum,sub_div,mul_div_assoc]

/-- Anderson-Rubin inversion without dividing by the first-stage
    coefficient. c is the critical t or the sensitivity-adjusted cutoff. -/
theorem arQuadratic (R F V W C t c : ℝ) :
    (R-t*F)^2 ≤ c^2*(V-2*t*C+t^2*W) ↔
    (F^2-c^2*W)*t^2 + 2*(c^2*C-R*F)*t + (R^2-c^2*V) ≤ 0 := by
  rw [← sub_nonpos]
  convert Iff.rfl using 2
  ring

theorem arInterval (a b c lo hi t : ℝ) (ha : 0 < a)
    (order : lo ≤ hi) (sum : b = -a*(lo+hi)) (prod : c = a*lo*hi) :
    a*t^2 + b*t + c ≤ 0 ↔ lo ≤ t ∧ t ≤ hi := by
  rw [show a*t^2+b*t+c = a*((t-lo)*(t-hi)) by rw [sum,prod]; ring,
      show (a*((t-lo)*(t-hi)) ≤ 0) ↔ ((t-lo)*(t-hi) ≤ 0) from by
        constructor
        · intro h
          by_contra! pos
          exact (not_lt_of_ge h) (mul_pos ha pos)
        · exact mul_nonpos_of_nonneg_of_nonpos ha.le, mul_nonpos_iff]
  constructor
  · rintro (⟨h,k⟩|⟨h,k⟩) <;> constructor <;> linarith
  · rintro ⟨h,k⟩
    exact Or.inl ⟨by linarith,by linarith⟩

end TopicsLean.Bias
