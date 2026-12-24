import TopicsLean.PoissonFE

namespace TopicsLean.Exposure
open Real Finset
variable {I : Type*} [Fintype I]

/-- Chapter 25. Conditional on each positive exposure. -/
theorem offset (η t : ℝ) (ht : 0 < t) :
    exp (η+1*log t) = t*exp η := by rw [one_mul,exp_add,exp_log ht,mul_comm]

/-- Every observation has the same score in the two formulations.
    Their objective functions differ by a parameter-free term. -/
theorem rateScore (x y t η : ℝ) (ht : 0 < t) :
    t*x*(y/t-exp η) = x*(y-exp (η+log t)) ∧
    y*(η+log t)-exp (η+log t) = t*(y/t*η-exp η)+y*log t := by
  rw [exp_add,exp_log ht]
  constructor <;> field_simp <;> ring

theorem maximizer {B : Type*} (y t : I → ℝ) (η : B → I → ℝ)
    (ht : ∀ i, 0 < t i) (b : B) :
    let F := fun v => ∑ i, (y i*(η v i+log (t i))-exp (η v i+log (t i)))
    let G := fun v => ∑ i, t i*(y i/t i*η v i-exp (η v i))
    (∀ v, F v ≤ F b) ↔ (∀ v, G v ≤ G b) := by
  intro F G
  have eq (v : B) : F v = G v + ∑ i, y i*log (t i) := by
    unfold F G
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (rateScore 1 (y i) (t i) (η v i) (ht i)).2
  simp only [eq,add_le_add_iff_right]

theorem rateVariance (mu t : ℝ) (ht : 0 < t) :
    mu/t^2 = (mu/t)/t := by field_simp; exact Or.inl (by ring)

/-- In a group with rate exp a the fitted exposure total fixes
    the intercept. Here u can also be a non-unit power of exposure. -/
theorem groupFit (u y : I → ℝ) (a : ℝ) (pos : 0 < ∑ i, u i)
    (score : ∑ i, (y i-u i*exp a) = 0) :
    exp a = (∑ i, y i)/(∑ i, u i) := by
  rw [sum_sub_distrib,← sum_mul,sub_eq_zero] at score
  rw [eq_div_iff pos.ne',score,mul_comm]

/-- For binary age, M_g = E[t^γ | g] and T_g = E[t | g].
    The contrast under a unit offset is exact iff the ratios agree. -/
theorem groupTarget (a b M₀ M₁ T₀ T₁ : ℝ) (hm : 0 < M₀) (hn : 0 < M₁)
    (ht : 0 < T₀) (hu : 0 < T₁) :
    let fit := log (exp (a+b)*M₁/T₁) - log (exp a*M₀/T₀)
    fit = b + (log (M₁/T₁)-log (M₀/T₀)) ∧
    (fit = b ↔ M₁/T₁=M₀/T₀) := by
  intro fit
  have eq : fit = b + (log (M₁/T₁)-log (M₀/T₀)) := by
    unfold fit
    rw [mul_div_assoc,mul_div_assoc,log_mul (exp_pos _).ne' (div_pos hn hu).ne',
      log_mul (exp_pos _).ne' (div_pos hm ht).ne', log_exp,log_exp]
    ring
  rw [eq]
  simp only [true_and,add_eq_left,sub_eq_zero]
  exact ⟨fun h => Real.log_injOn_pos (div_pos hn hu) (div_pos hm ht) h,congrArg log⟩

/-- Equal mean exposure is insufficient. At elasticity one half,
    compare exposures 1 and 9 with constant exposure 5. -/
theorem equalMeans :
    ((1:ℝ)+9)/2=5 ∧ (sqrt 1+sqrt 9)/2/5 < sqrt 5/5 := by
  have h : sqrt 9 = 3 := by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num
  have h5 : 2 < sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [sqrt_one,h]
  constructor <;> linarith

/-- Profile the two age intercepts. Conditional information for
    the common exposure elasticity is a sum of within-age squares. -/
theorem information (μ l : I → ℝ) (m : ℝ)
    (mean : ∑ i, μ i*l i = (∑ i, μ i)*m) :
    ∑ i, μ i*(l i-m)^2 = (∑ i, μ i*(l i)^2)-(∑ i, μ i)*m^2 := by
  have eq (i : I) : μ i*(l i-m)^2 = μ i*(l i)^2-μ i*l i*(2*m)+μ i*m^2 := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← sum_mul,mean]
  ring

theorem wald (g se c : ℝ) (hs : 0 < se) :
    |(g-1)/se| ≤ c ↔ g-c*se ≤ 1 ∧ 1 ≤ g+c*se := by
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,abs_le]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

end TopicsLean.Exposure
