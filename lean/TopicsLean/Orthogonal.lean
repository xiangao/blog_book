import TopicsLean.OneStep

namespace TopicsLean.OneStep
open Finset

/-- The first arm has true mean 1/2 and propensity 3/4. An outcome
    estimate of 3/5 and propensity 1/4 double the absolute plug-in bias. -/
theorem farther :
    let e := (1:ℝ)/4
    let p := (3:ℝ)/4
    let a := (3:ℝ)/5
    let m := (1:ℝ)/2
    |a-m + p*(m-a)/e| = 1/5 ∧ |a-m| = 1/10 := by norm_num

/-- Two equally likely cells. The same L² error can transmit fully
    to the marginal mean or disappear in averaging. -/
theorem cancel (r : ℝ) :
    (r^2 + (-r)^2)/2 = r^2 ∧ (r + -r)/2 = 0 ∧ (r+r)/2 = r := by
  constructor
  · ring
  constructor <;> ring

/-- Consistency and positive support do not imply heterogeneous
    responses can be recovered from the unconditional regression. -/
theorem assignmentMean :
    let p := (1:ℝ)/4
    let u := (3:ℝ)/4
    let v := (1:ℝ)/4
    p*u+(1-p)*v = 3/8 ∧ u-v = 1/2 ∧ u ≠ 3/8 := by norm_num

/-- The PLR conditional score is a quadratic in the nuisance errors
    r (outcome) and s (treatment), with no first-order term. -/
theorem plrDrift (p u v θ r s : ℝ) :
    let l := p*u+(1-p)*v
    let m := p+s
    p*(u-(l+r)-θ*(1-m))*(1-m)+(1-p)*(v-(l+r)-θ*(0-m))*(0-m)
      = p*(1-p)*(u-v-θ)+s*(r-θ*s) := by dsimp; ring

theorem plrDirection (p u v θ r s : ℝ) :
    let l := p*u+(1-p)*v
    HasDerivAt (fun t =>
      p*(u-(l+t*r)-θ*(1-(p+t*s)))*(1-(p+t*s))+
      (1-p)*(v-(l+t*r)-θ*(0-(p+t*s)))*(0-(p+t*s))) 0 0 := by
  intro l
  have e (t : ℝ) :
      p*(u-(l+t*r)-θ*(1-(p+t*s)))*(1-(p+t*s))+
      (1-p)*(v-(l+t*r)-θ*(0-(p+t*s)))*(0-(p+t*s)) =
      p*(1-p)*(u-v-θ)+t^2*(s*(r-θ*s)) := by
    unfold l
    rw [plrDrift]
    ring
  simp_rw [e]
  simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (s*(r-θ*s))).const_add
    (p*(1-p)*(u-v-θ))

theorem ivDirection (p u v θ r s t : ℝ) :
    let g := p*u+(1-p)*v-θ*p
    p*(u-θ-(g+t*r))*(1-(p+t*s))+(1-p)*(v-(g+t*r))*(0-(p+t*s)) =
      p*(1-p)*(u-v-θ)+t^2*(r*s) := by dsimp; ring

theorem armDirection (p m r s : ℝ) (hp : 0 < p) :
    HasDerivAt (fun t : ℝ => m+t*r + p*(m-(m+t*r))/(p+t*s)) 0 0 := by
  have a := ((hasDerivAt_id' (0:ℝ)).mul_const r).const_add m
  have b := ((hasDerivAt_id' (0:ℝ)).mul_const s).const_add p
  convert a.add (((a.const_sub m).const_mul p).div b (by simpa using hp.ne')) using 1
  simp
  field_simp
  ring

variable {I : Type*} [Fintype I]

/-- X,Y here denote held-out treatment and outcome residuals. -/
theorem residualFit (x y : I → ℝ) (θ : ℝ) (h : 0 < ∑ i, (x i)^2) :
    (∑ i, (y i-θ*x i)*x i) = 0 ↔ θ = (∑ i, y i*x i)/(∑ i, (x i)^2) := by
  simp only [sub_mul,mul_assoc,← sq,sum_sub_distrib,← mul_sum,sub_eq_zero,eq_div_iff h.ne']
  exact eq_comm

theorem residualLoss (x y : I → ℝ) (θ b : ℝ)
    (h : ∑ i, (y i-θ*x i)*x i = 0) :
    (∑ i, (y i-b*x i)^2) - (∑ i, (y i-θ*x i)^2) =
      (b-θ)^2*(∑ i, (x i)^2) := by
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, ((b-θ)^2*(x i)^2 - 2*(b-θ)*((y i-θ*x i)*x i)) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [sum_sub_distrib,← mul_sum,← mul_sum,h,mul_zero,sub_zero]

/-- Equal propensities suffice even when the treatment effects vary. -/
theorem constant (q τ : I → ℝ) (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (mass : ∑ i, q i = 1) :
    (∑ i, q i*(p*(1-p))*τ i)/(∑ i, q i*(p*(1-p))) = ∑ i, q i*τ i := by
  simp_rw [mul_right_comm (q _) (p*(1-p)) (τ _)]
  rw [← sum_mul,← sum_mul,mass,one_mul,mul_div_cancel_right₀ _ (mul_pos hp (sub_pos.mpr hq)).ne']

/-- Pointwise bound for a binary-outcome arm score. d is the matching
    indicator. The fitted regression a may lie outside the unit interval. -/
theorem scoreError (d y m p a e c : ℝ) (hd : d=0 ∨ d=1)
    (hy : |y-m| ≤ 1) (hc : 0 < c) (hp : c ≤ p) (he : c ≤ e) (top : e ≤ 1) :
    |(a+d*(y-a)/e) - (m+d*(y-m)/p)| ≤ |a-m|/c + |e-p|/c^2 := by
  have pe := hc.trans_le he
  have pp := hc.trans_le hp
  rcases hd with rfl|rfl
  · simp only [zero_mul,zero_div,add_zero]
    have h : |a-m| ≤ |a-m|/c := by
      rw [le_div_iff₀ hc]
      exact mul_le_of_le_one_right (abs_nonneg _) (he.trans top)
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have k : (a+1*(y-a)/e)-(m+1*(y-m)/p) =
      (e-1)*(a-m)/e - (e-p)*(y-m)/(e*p) := by field_simp; ring
  rw [k]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_mul,abs_of_pos pe]
    refine div_le_div₀ (abs_nonneg _) ?_ hc he
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith))
  · rw [abs_div,abs_mul,abs_of_pos (mul_pos pe pp)]
    exact div_le_div₀ (abs_nonneg _) (mul_le_of_le_one_right (abs_nonneg _) hy)
      (by positivity) (by rw [sq]; exact mul_le_mul he hp hc.le pe.le)

/-- For a binary response, use within-arm Bernoulli variances.
    The second moment includes variation in the conditional treatment gain. -/
theorem binaryVariance (p u v θ : ℝ) (lo : 0 < p) (hi : p < 1) :
    let a := u-v-θ
    p*(u*(a+(1-u)/p)^2+(1-u)*(a-u/p)^2) +
    (1-p)*(v*(a-(1-v)/(1-p))^2+(1-v)*(a+v/(1-p))^2) =
      a^2 + u*(1-u)/p + v*(1-v)/(1-p) := by
  intro a
  have h := sub_pos.mpr hi
  field_simp
  ring

end TopicsLean.OneStep
