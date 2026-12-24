import TopicsLean.TobitScore

namespace TopicsLean.Censor
open Real Finset CausalEconometrics.PoissonIV TopicsLean.Probit
noncomputable section

/-- z is the fitted location divided by scale. k is inverse scale.
    Constants in the log likelihood independent of the fit are omitted. -/
def ll (y z k : ℝ) := if y ≤ 0 then log (Φ (-z)) else log k-(k*y-z)^2/2
def dir (y z k h g : ℝ) := if y ≤ 0 then -mills (-z)*h else
  g/k-(k*y-z)*(g*y-h)

theorem direction (y z k h g : ℝ) (p : 0 < k) :
    HasDerivAt (fun t => ll y (z+t*h) (k+t*g)) (dir y z k h g) 0 := by
  have u := ((hasDerivAt_id' (0:ℝ)).mul_const h).const_add z
  have v := ((hasDerivAt_id' (0:ℝ)).mul_const g).const_add k
  by_cases e : y ≤ 0
  · simp only [ll,dir,if_pos e]
    have r := (cdfDerivative (-z)).comp_of_eq 0 u.neg (by simp)
    convert r.log (by simpa using (show Φ (-z) ≠ 0 from (standardNormalScore _).2.2.ne')) using 1
    simp [mills]
    ring
  · simp only [ll,dir,if_neg e]
    convert (v.log (by simpa using p.ne')).sub ((((v.mul_const y).sub u).pow 2).div_const 2)
      using 1
    simp
    ring

theorem tangent (y z k u r : ℝ) (pk : 0 < k) (pr : 0 < r) :
    ll y u r - ll y z k ≤ dir y z k (u-z) (r-k) ∧
    (u ≠ z ∨ (0 < y ∧ r ≠ k) →
      ll y u r - ll y z k < dir y z k (u-z) (r-k)) := by
  unfold ll dir
  split
  next h =>
    by_cases e : u = z
    · simp [e,not_lt.mpr h]
    have n : -(u-z) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr e)
    have b := (terzaNormalRemainder (-z) _ n).2
    change (-(u-z))^2/2 + log (Φ (-z+ -(u-z))) - log (Φ (-z)) -
      mills (-z)* -(u-z) < (-(u-z))^2/2 at b
    rw [show -z+ -(u-z) = -u by ring] at b
    exact ⟨by linarith,fun _ => by linarith⟩
  next h =>
    by_cases e : r = k
    · subst r
      rw [sub_self,zero_div,zero_mul]
      constructor
      · nlinarith [sq_nonneg (u-z)]
      · rintro (b|⟨_,b⟩)
        · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr b)]
        · exact (b rfl).elim
    have a := log_lt_sub_one_of_pos (div_pos pr pk) (fun h => e ((div_eq_one_iff_eq pk.ne').mp h))
    rw [log_div pr.ne' pk.ne'] at a
    have j : (r-k)/k = r/k-1 := by rw [sub_div,div_self pk.ne']
    rw [j]
    have q := sq_nonneg ((r*y-u)-(k*y-z))
    exact ⟨by nlinarith only [a,q],fun _ => by nlinarith only [a,q]⟩

/-- A stationary fit strictly dominates every alternative that changes
    any fitted scaled location, or precision with a positive observation. -/
theorem optimum {I : Type*} [Fintype I] (y z u : I → ℝ) (k r : ℝ)
    (pk : 0 < k) (pr : 0 < r) (pos : ∃ i, 0 < y i)
    (score : ∑ i, dir (y i) (z i) k (u i-z i) (r-k) = 0)
    (different : u ≠ z ∨ r ≠ k) :
    (∑ i, ll (y i) (u i) r) < ∑ i, ll (y i) (z i) k := by
  rw [← sub_neg,← sum_sub_distrib,← score]
  apply sum_lt_sum (fun i _ => (tangent _ _ _ _ _ pk pr).1)
  rcases different with a|b
  · obtain ⟨i,h⟩ := Function.ne_iff.mp a
    exact ⟨i,mem_univ _,(tangent _ _ _ _ _ pk pr).2 (.inl h)⟩
  obtain ⟨i,h⟩ := pos
  exact ⟨i,mem_univ _,(tangent _ _ _ _ _ pk pr).2 (.inr ⟨h,b⟩)⟩

theorem localToGlobal {I : Type*} [Fintype I] (y z u : I → ℝ) (k r : ℝ)
    (pk : 0 < k) (pr : 0 < r) (pos : ∃ i, 0 < y i)
    (fit : IsLocalMax (fun t => ∑ i, ll (y i) (z i+t*(u i-z i)) (k+t*(r-k))) 0)
    (different : u ≠ z ∨ r ≠ k) :
    (∑ i, ll (y i) (u i) r) < ∑ i, ll (y i) (z i) k :=
  optimum y z u k r pk pr pos (fit.hasDerivAt_eq_zero (HasDerivAt.sum fun i _ =>
    direction (y i) (z i) k (u i-z i) (r-k) pk)) different

/-- The known asymmetric density (1+t)/2 on [-1,1] gives a usable
    censored mean. It puts one quarter of its mass at or below zero. -/
theorem asymmetric :
    let f := fun t : ℝ => (1+t)/2
    (∫ t in (-1:ℝ)..1, f t) = 1 ∧ (∫ t in (-1:ℝ)..0, f t) = 1/4 ∧
    (∫ t in (-1:ℝ)..0, t*f t)/(∫ t in (-1:ℝ)..0, f t) = -1/3 := by
  dsimp
  have mass (b : ℝ) : (∫ t in (-1:ℝ)..b, (1+t)/2) =
      ((b-(-1))+(b^2-(-1)^2)/2)/2 := by
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),
      intervalIntegral.integral_const,integral_id]
    simp
  simp_rw [mass,show ∀ t : ℝ, t*((1+t)/2) = (t+t^2)/2 from fun t => by ring]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop),integral_id,integral_pow]
  norm_num

end
end TopicsLean.Censor
