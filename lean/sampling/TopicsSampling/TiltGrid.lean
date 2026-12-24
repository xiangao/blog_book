module
public import TopicsSampling.TiltEdge

@[expose] public section
open MeasureTheory Finset Real
namespace TopicsSampling.Tilt

theorem uniformTop {d : ℝ} (hd : 0 < d) :
    let w := exp d / ∫ x in (0:ℝ)..1, exp (d*x)
    w = d / (1-exp (-d)) ∧ d ≤ w := by
  dsimp
  rw [exponential _ _ _ hd.ne',mul_one,mul_zero,exp_zero]
  have h : 0 < 1-exp (-d) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have k : 0 < exp d - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hd)
  have e : exp d / ((exp d-1)/d) = d/(1-exp (-d)) := by
    rw [exp_neg]; field_simp
  rw [e]
  exact ⟨rfl,(le_div_iff₀ h).mpr (by nlinarith [mul_pos hd (exp_pos (-d))])⟩

/-- Integrating x times the exponential gives a within-cell
    correction to the midpoint whenever the tilt is nonzero. -/
theorem cellMean (a h d : ℝ) (hd : d ≠ 0) (hh : 0 < h) :
    (∫ x in a-h..a+h, x*exp (d*x)) / (∫ x in a-h..a+h, exp (d*x)) =
      a + h*((exp (d*(a+h))+exp (d*(a-h)))/(exp (d*(a+h))-exp (d*(a-h)))) - 1/d := by
  have f (x : ℝ) : HasDerivAt (fun z => (z-1/d)*exp (d*z)/d) (x*exp (d*x)) x := by
    convert (((hasDerivAt_id' x).sub_const (1/d)).mul ((hasDerivAt_id' x).const_mul d).exp).div_const
      d using 1
    field_simp
    ring
  have e : exp (d*(a+h))-exp (d*(a-h)) ≠ 0 := sub_ne_zero.mpr (fun eq =>
    hd (or_iff_not_imp_left.mp (mul_eq_mul_right_iff.mp
      (show (a+h)*d = (a-h)*d by simpa [mul_comm] using exp_injective eq)) (by linarith)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => f x)
    (Continuous.intervalIntegrable (by fun_prop) _ _),exponential _ _ _ hd]
  have algebra (x y : ℝ) (ne : x-y ≠ 0) :
      ((a+h-1/d)*x/d-(a-h-1/d)*y/d)/((x-y)/d) = a+h*((x+y)/(x-y))-1/d := by
    field_simp [ne]
    ring
  exact algebra _ _ e

theorem normalized {I : Type*} [Fintype I] (p : ℝ) (w : I → ℝ) (s : (∑ i, w i) ≠ 0) :
    p + (1-p)*(∑ i, w i/(∑ j, w j)) = 1 := by
  rw [← sum_div,div_self s]; ring

theorem massError (y u c : ℝ) (h : c ≠ 0) :
    (y-u)/c+u-y = (1-c)/c*(y-u) := by field_simp; ring

theorem zero (y u : ℝ) : (y-u)/1+u = y := by ring

theorem side (w z p : ℝ) (_hp : 0 < p) : w/(z/p) = p*w/z := by rw [div_div_eq_mul_div,mul_comm]

/-- T is the sum of score values in one market and n is its size.
    The difference between the two centering conventions depends on
    deviations in market size. -/
theorem market (T n avg m : ℝ) :
    (T-avg*m)^2 = (T-n*m)^2+2*(T-n*m)*((n-avg)*m)+((n-avg)*m)^2 := by ring

theorem centeredTotals {I : Type*} [Fintype I] (t n : I → ℝ) (m : ℝ)
    (total : (∑ i, t i) = (∑ i, n i)*m) :
    (∑ i, (t i - n i*m)) = 0 := by rw [sum_sub_distrib,← sum_mul,total,sub_self]

theorem constantMarkets :
    let y := (1:ℝ)
    let a := y
    let b := 2*y
    (a-y)^2+(b-2*y)^2 = 0 ∧ (a-3/2*y)^2+(b-3/2*y)^2 = 1/2 := by norm_num

end TopicsSampling.Tilt
