import TopicsLean.Censor

open Filter Real MeasureTheory
open scoped Topology
namespace TopicsLean.Censor

/-- Fix a control stratum. The two-step diagnostic subtracts the
    positive-side outcome from the atom mean, reversing the jump sign.
    A continuous structural mean and constant conditional error under
    the null imply a zero limit. -/
theorem discontinuity (g u : ℝ → ℝ) (h : ContinuousWithinAt g (Set.Ici 0) 0)
    (v : ℝ) (hu : Tendsto u (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t => (g 0 + u 0) - (g t + u t)) (𝓝[>] 0) (𝓝 (u 0-v)) := by
  have e : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    h.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  simpa using (e.add hu).const_sub (g 0 + u 0)

/-- Normal equations for the intercept using normalized weights on the
    positive side, regressor t/h and dependent variable atom minus Y.
    m,v are weighted first and second moments, r,s are the weighted
    errors around the limiting intercept and their first moments. -/
theorem localFit (m v a b d r s : ℝ) (h : m^2 < v)
    (first : d+r = a+b*m) (second : d*m+s = a*m+b*v) :
    a-d = (v*r-m*s)/(v-m^2) := by
  rw [eq_div_iff (sub_pos.mpr h).ne']
  linear_combination -v*first + m*second

theorem localLimit (m v a b r s : ℕ → ℝ) (M V d : ℝ)
    (hm : Tendsto m atTop (𝓝 M)) (hv : Tendsto v atTop (𝓝 V))
    (hr : Tendsto r atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0))
    (rank : M^2 < V)
    (first : ∀ᶠ n in atTop, d+r n = a n+b n*m n)
    (second : ∀ᶠ n in atTop, d*m n+s n = a n*m n+b n*v n) :
    Tendsto a atTop (𝓝 d) := by
  have k := ((hv.mul hr).sub (hm.mul hs)).div
    (hv.sub (hm.pow 2)) (sub_pos.mpr rank).ne'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have j := k.norm
  simp only [mul_zero,sub_self,zero_div,norm_zero] at j
  apply j.congr'
  filter_upwards [first,second,(hm.pow 2).eventually_lt hv rank] with n f g h
  rw [localFit _ _ _ _ _ _ _ h f g]
  rfl

/-- Half the mass is at zero and the rest uniform on (0,h).
    For Y=T², the quadratic is smooth even at zero. Yet the best
    regression on 1,T,1(T>0) has indicator coefficient -h²/6. -/
theorem smoothLoss (h a b d : ℝ) :
    (∫ x in (0:ℝ)..1, ((h*x)^2-a-b*(h*x)-d)^2) =
    h^4/180 + (a+d+h^2/6+(b-h)*h/2)^2 + ((b-h)*h)^2/12 := by
  let c := a+d
  let F := fun x : ℝ => h^4*x^5/5 - b*h^3*x^4/2 +
    (b^2-2*c)*h^2*x^3/3 + b*h*c*x^2 + c^2*x
  have der (x : ℝ) : HasDerivAt F (((h*x)^2-a-b*(h*x)-d)^2) x := by
    have u := (((((((hasDerivAt_id' x).pow 5).const_mul (h^4)).div_const 5).sub
        ((((hasDerivAt_id' x).pow 4).const_mul (b*h^3)).div_const 2)).add
        ((((hasDerivAt_id' x).pow 3).const_mul ((b^2-2*c)*h^2)).div_const 3)).add
        (((hasDerivAt_id' x).pow 2).const_mul (b*h*c))).add
        ((hasDerivAt_id' x).const_mul (c^2))
    convert u using 1
    dsimp [c]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F,c]
  ring

theorem falsePositive (h a b d : ℝ) (hp : 0 < h) :
    let loss := fun u v w : ℝ => u^2 +
      (∫ x in (0:ℝ)..1, ((h*x)^2-u-v*(h*x)-w)^2)
    loss 0 h (-(h^2)/6) ≤ loss a b d ∧ -(h^2)/6 ≠ 0 := by
  dsimp only
  rw [smoothLoss,smoothLoss]
  refine ⟨?_,div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hp.ne')) (by norm_num)⟩
  linarith only [sq_nonneg a,sq_nonneg (a+d+h^2/6+(b-h)*h/2),sq_nonneg ((b-h)*h)]

theorem uniqueJump (h a b d : ℝ) (hp : 0 < h)
    (fit : a^2 + (∫ x in (0:ℝ)..1, ((h*x)^2-a-b*(h*x)-d)^2) ≤ h^4/180) :
    a = 0 ∧ b = h ∧ d = -(h^2)/6 := by
  rw [smoothLoss] at fit
  have x := sq_nonneg a
  have y := sq_nonneg (a+d+h^2/6+(b-h)*h/2)
  have z := sq_nonneg ((b-h)*h)
  have s : a = 0 := sq_eq_zero_iff.mp (by linarith)
  have t : b = h := sub_eq_zero.mp ((mul_eq_zero.mp
    (sq_eq_zero_iff.mp (show ((b-h)*h)^2=0 by linarith))).resolve_right hp.ne')
  have u := sq_eq_zero_iff.mp (show (a+d+h^2/6+(b-h)*h/2)^2=0 by linarith)
  rw [t,s] at u
  exact ⟨s,t,by linarith⟩

/-- A continuous dependence of the disturbance on the dose passes
    the boundary test although it is nonconstant. -/
theorem falseNegative : Tendsto (fun t : ℝ => 0-t) (𝓝[>] 0) (𝓝 0) ∧
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ (0-s) ≠ (0-t) := by
  refine ⟨?_,1,2,by norm_num⟩
  have k : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using k.neg

end TopicsLean.Censor
