import TopicsLean.Targets

namespace TopicsLean.TreatmentFit
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Both sets of coefficients include an intercept. An observation's
    contribution to weighted least squares is assigned to its own arm. -/
noncomputable def loss (x : I → J → ℝ) (y w : I → ℝ) (b : J → ℝ) :=
  ∑ i, w i * (y i - ∑ j, x i j * b j)^2

noncomputable def joint (x : I → J → ℝ) (y w d : I → ℝ) (b c : J → ℝ) :=
  ∑ i, w i * (y i - ∑ j, x i j * (b j + d i * c j))^2

theorem splitLoss (x : I → J → ℝ) (y w d : I → ℝ) (b c : J → ℝ)
    (bin : ∀ i, d i = 0 ∨ d i = 1) :
    joint x y w d b c = loss x y (fun i => w i*(1-d i)) b +
      loss x y (fun i => w i*d i) (b+c) := by
  unfold joint loss
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases bin i with h | h <;> simp [h]

/-- Equality of sets of minimizers, including singular designs. -/
theorem interacted (x : I → J → ℝ) (y w d : I → ℝ) (b c : J → ℝ)
    (bin : ∀ i, d i = 0 ∨ d i = 1) :
    let L := loss x y (fun i => w i*(1-d i))
    let U := loss x y (fun i => w i*d i)
    (∀ a z, joint x y w d b c ≤ joint x y w d a z) ↔
      (∀ a, L b ≤ L a) ∧ (∀ z, U (b+c) ≤ U z) := by
  intro L U
  simp only [fun a z => splitLoss x y w d a z bin]
  constructor
  · intro h
    constructor
    · intro a
      simpa [add_sub_cancel] using h a (b+c-a)
    · intro z
      simpa using h b (z-b)
  · rintro ⟨l,u⟩ a z
    exact add_le_add (l a) (u _)

theorem margins (x : I → J → ℝ) (v : I → ℝ) (b c : J → ℝ) :
    (∑ i, v i * ((∑ j, x i j * (b j+c j)) - ∑ j, x i j * b j)) =
      ∑ j, (∑ i, v i * x i j) * c j := by
  simp only [mul_add,sum_add_distrib,add_sub_cancel_left,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

/-- The weighted slope with a binary regressor and an intercept. -/
theorem binarySlope (t u y z a b : ℝ) (ht : 0 < t) (hu : 0 < u)
    (intercept : y-t*(a+b)+(z-u*a) = 0) (treated : y-t*(a+b) = 0) :
    b = y/t - z/u := by
  rw [show y = t*(a+b) by linarith,show z = u*a by linarith,
      mul_div_cancel_left₀ _ ht.ne',mul_div_cancel_left₀ _ hu.ne']
  ring

/-- AIPW can be written relative to two different starting estimates. -/
theorem rawForm (D Y e a b : ℝ) :
    Targets.score D e Y Y a b =
      D*Y/e - (1-D)*Y/(1-e) + ((1-D/e)*a - (1-(1-D)/(1-e))*b) := by
  unfold Targets.score
  simp only [div_eq_mul_inv]
  ring

theorem correctPropensity (p u v a b : ℝ) (lo : 0 < p) (hi : p < 1) :
    ((1-p/p)*a - (1-(1-p)/(1-p))*b) = 0 ∧
    p*(u-a)/p - (1-p)*(v-b)/(1-p) = (u-v)-(a-b) := by
  have hn := (sub_pos.mpr hi).ne'
  simp only [div_self lo.ne',div_self hn,mul_div_cancel_left₀ _ lo.ne',
    mul_div_cancel_left₀ _ hn]
  constructor <;> ring

omit [Fintype I] in
/-- On a true propensity level set, every function of the covariates
    has the same conditional mean in both arms as in the full set.
    Conditional expectations of potential-outcome indicators may serve
    as f under conditional exchangeability. -/
theorem level (s : Finset I) (q p f : I → ℝ) (r : ℝ)
    (same : ∀ i ∈ s, p i = r) (hr : 0 < r) (hi : r < 1) :
    let avg := (∑ i ∈ s, q i * f i)/(∑ i ∈ s, q i)
    (∑ i ∈ s, q i * p i * f i)/(∑ i ∈ s, q i * p i) = avg ∧
    (∑ i ∈ s, q i * (1-p i) * f i)/(∑ i ∈ s, q i * (1-p i)) = avg := by
  intro avg
  have scale (w : I → ℝ) (a : ℝ) (ha : 0 < a) (hw : ∀ i ∈ s, w i = a) :
      (∑ i ∈ s, q i * w i * f i)/(∑ i ∈ s, q i * w i) = avg := by
    have n : (∑ i ∈ s, q i * w i * f i) = a * ∑ i ∈ s, q i * f i := by
      rw [mul_sum]
      exact sum_congr rfl fun i h => by rw [hw i h];ring
    have d : (∑ i ∈ s, q i * w i) = a * ∑ i ∈ s, q i := by
      rw [mul_sum]
      exact sum_congr rfl fun i h => by rw [hw i h,mul_comm]
    rw [n,d,mul_div_mul_left _ _ ha.ne']
  exact ⟨scale p r hr same,scale _ _ (sub_pos.mpr hi) fun i h => by rw [same i h]⟩

/-- Even exact matching on a constant fitted score can be misleading.
    Two equally frequent types have no treatment effect. The outcome
    equals type and the true probabilities differ. -/
theorem hiddenSelection :
    let p : Fin 2 → ℝ := ![1/4,3/4]
    let y : Fin 2 → ℝ := ![0,1]
    let e : Fin 2 → ℝ := ![1/2,1/2]
    (∑ i, p i * e i) = (∑ i, (1-p i) * e i) ∧
    (∑ i, p i * y i)/(∑ i, p i) - (∑ i, (1-p i) * y i)/(∑ i, (1-p i)) = 1/2 ∧
    (∑ i, (y i-y i)) = 0 := by norm_num [Fin.sum_univ_succ]

/-- If the fitted mean is correct, any covariate-dependent weights
    preserve the population normal equations. Group scores by stratum. -/
theorem reweight (w x r m a : I → ℝ) (ha : ∀ i, a i = m i) :
    ∑ i, w i * x i * (r i * m i - r i * a i) = 0 := by simp [ha]

/-- For a common intercept and slope on treatment, the residualized
    target score is the arm-weighted difference of means when every
    included covariate is balanced. The two weight vectors are normalized. -/
theorem adjustedSlope {K : Type*} [Fintype K] (w y : I → ℝ) (v z : K → ℝ)
    (x : I → J → ℝ) (u : K → J → ℝ) (b : J → ℝ) (a τ : ℝ)
    (one : ∑ i, w i = 1) (two : ∑ k, v k = 1)
    (balance : ∀ j, ∑ i, w i*x i j = ∑ k, v k*u k j)
    (treated : ∑ i, w i * (y i - (a+τ+∑ j, b j*x i j)) = 0)
    (control : ∑ k, v k * (z k - (a+∑ j, b j*u k j)) = 0) :
    τ = (∑ i, w i*y i) - ∑ k, v k*z k := by
  have h : (∑ i, w i*(∑ j, b j*x i j)) = ∑ k, v k*(∑ j, b j*u k j) := by
    simp only [mul_sum]
    rw [sum_comm,sum_comm (f := fun k j => v k * (b j * u k j))]
    apply sum_congr rfl
    intro j _
    simp only [show ∀ i, w i * (b j * x i j) = b j * (w i * x i j) from fun i => mul_left_comm _ _ _,
      show ∀ k, v k * (b j * u k j) = b j * (v k * u k j) from fun k => mul_left_comm _ _ _,← mul_sum,balance]
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,one,two,one_mul] at treated control
  linarith

end TopicsLean.TreatmentFit
