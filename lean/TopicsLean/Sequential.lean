import TopicsLean.Modified

namespace TopicsLean.Modified
open Finset

variable {A H : Type*} [Fintype A] [Fintype H]

/-- Average over fresh independent policy draws conditional on
    a history. Randomization can move mass in both directions. -/
noncomputable def randomized (p : A → ℝ) (d : A → A → ℝ) (b : A) :=
  ∑ a, p a * d a b

theorem randomTest (p : A → ℝ) (d : A → A → ℝ) (m : A → ℝ) :
    (∑ b, randomized p d b * m b) = ∑ a, p a * ∑ b, d a b * m b := by
  simp only [randomized,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem randomSupport (p : A → ℝ) (d : A → A → ℝ)
    (positive : ∀ a b, p a ≠ 0 → d a b ≠ 0 → p b ≠ 0) (b : A) (h : p b = 0) :
    randomized p d b = 0 := by
  refine sum_eq_zero fun a _ => ?_
  by_cases e : p a = 0
  · rw [e,zero_mul]
  rw [show d a b = 0 from by_contra fun f => positive a b e f h,mul_zero]

/-- Binary half-switch. A natural zero stays zero and a natural one
    is retained with probability one half. -/
theorem coin (p : ℝ) :
    let law : Bool → ℝ := fun a => if a then p else 1-p
    let d : Bool → Bool → ℝ := fun a b => if a then 1/2 else if b then 0 else 1
    randomized law d true = p/2 ∧ randomized law d false = 1-p/2 := by
  norm_num [randomized,Fintype.sum_bool]
  constructor <;> ring

/-- Ratio from a classifier trained on equally many shifted and
    unmodified rows, at a fixed history with shared sampling mass. -/
theorem stackOdds (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    (q/(p+q))/(1-q/(p+q)) = q/p := by
  have h : 0 < p+q := by linarith
  rw [show 1-q/(p+q) = p/(p+q) by field_simp]
  field_simp

/-- A deterministic rule requires an exact zero for nonfollowers.
    Any strictly interior fitted probability gives positive odds. -/
theorem follower (p c : ℝ) (hp : 0 < p) (hc : 0 < c) (h : c < 1) :
    (0:ℝ)/p = 0 ∧ 0 < c/(1-c) ∧ (1:ℝ)/p ≥ 1 ↔ p ≤ 1 := by
  rw [zero_div,ge_iff_le,le_div_iff₀ hp,one_mul]
  simp [div_pos hc (sub_pos.mpr h)]

/-- At a given history p is the natural action law, q the shifted
    law, r the fitted ratio, m the fitted regression and u the actual
    conditional mean of the response passed back from the next visit. -/
noncomputable def augmented (p q r m u : A → ℝ) :=
  ∑ a, (q a*m a + p a*r a*(u a-m a))

theorem remainder (p q r m u v : A → ℝ) :
    augmented p q r m u - (∑ a, q a*v a) =
    (∑ a, (q a-p a*r a)*(m a-u a)) + ∑ a, q a*(u a-v a) := by
  unfold augmented
  rw [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- A later bias is transported under the policy. At any one stage
    either the conditional mean of the augmented response or the
    ratio can remove the new bias. -/
theorem double (p q r m u : A → ℝ)
    (ok : ∀ a, p a*r a = q a ∨ m a = u a) :
    augmented p q r m u = ∑ a, q a*u a := by
  apply sub_eq_zero.mp
  rw [remainder]
  simp only [sub_self,mul_zero,sum_const_zero,add_zero]
  apply sum_eq_zero
  intro a _
  rcases ok a with h|h <;> simp [h]

noncomputable def future (k : A → H → ℝ) (v : H → ℝ) (a : A) :=
  ∑ j, k a j*v j

/-- Finite histories, arbitrary number of decisions. The stages
    where the ratios are correct need not form an initial or final
    segment. V and U are policy and augmented conditional values.
    K is the conditional law of the next history given this action. -/
theorem sequential (n : ℕ) (p q r m : ℕ → H → A → ℝ)
    (K : ℕ → H → A → H → ℝ) (V U : ℕ → H → ℝ) (last : U n = V n)
    (target : ∀ t < n, ∀ h, V t h = ∑ a, q t h a * future (K t h) (V (t+1)) a)
    (reg : ∀ t < n, ∀ h, U t h = augmented (p t h) (q t h) (r t h) (m t h)
      (future (K t h) (U (t+1))))
    (ok : ∀ t < n, ∀ h a, p t h a*r t h a = q t h a ∨
      m t h a = future (K t h) (U (t+1)) a) :
    ∀ t ≤ n, U t = V t := by
  intro t ht
  induction ht using Nat.decreasingInduction with
  | self => exact last
  | of_succ t h ih =>
    funext j
    rw [reg t h,double _ _ _ _ _ (ok t h j),ih,target t h]

/-- Unroll two augmented responses for a single observation. -/
theorem cumulative (s₁ s₂ m₁ m₂ y r₁ r₂ : ℝ) :
    s₁+r₁*(s₂+r₂*(y-m₂)-m₁) = s₁+r₁*(s₂-m₁)+r₁*r₂*(y-m₂) := by ring

/-- A time-two intercept fit using only the second ratio need not
    solve the score using the product of both ratios. Both ratios
    in the example are positive and average to one. -/
theorem separateScores :
    let r : Bool → ℝ := fun b => if b then 1.5 else 0.5
    let e : Bool → ℝ := fun b => if b then 0.25 else -0.25
    (∑ b, e b) = 0 ∧ (∑ b, r b*e b) = 0.25 := by
  norm_num [Fintype.sum_bool]

/-- For the half-switch the sum of the intercept and the baseline
    term is unchanged. Replacing the true earlier slope by a linear
    projection slope changes the target only via their difference.
    The hypothesis is the population intercept normal equation. -/
theorem projectionError (a b c p : ℝ) (center : a+b*p = c+0.9*p) :
    (a+b*p/2) - (c+0.9*p/2) = (0.9-b)*p/2 := by linarith

theorem decisions (x e f a z : ℝ) :
    let y := fun a b : ℝ => b+0.25*x+0.4*a+e+0.5*a+f
    y a 1-y a 0 = 1 ∧ y 1 z-y 0 z = 0.9 ∧ y 1 1-y 0 0 = 1.9 := by
  dsimp
  constructor
  · ring
  · constructor <;> ring

open MeasureTheory

/-- Smooth inverse branches can overlap in their argument y. Only
    the original input regions must partition the original support.
    G b y is the natural dose producing y in branch b. -/
theorem inverseBranches {B : Type*} [Fintype B] (S : B → Set ℝ)
    (G J : B → ℝ → ℝ) (d p f : ℝ → ℝ)
    (ms : ∀ b, MeasurableSet (S b))
    (mg : ∀ b, MeasurableSet (G b '' S b))
    (partition : Pairwise (Function.onFun Disjoint (fun b => G b '' S b)))
    (inverse : ∀ b, ∀ y ∈ S b, d (G b y) = y)
    (der : ∀ b, ∀ y ∈ S b, HasDerivWithinAt (G b) (J b y) (S b) y)
    (i : Integrable (fun x => p x*f (d x))) :
    (∫ x in ⋃ b, G b '' S b, p x*f (d x)) =
      ∑ b, ∫ y in S b, |J b y| * p (G b y)*f y := by
  rw [integral_fintype_iUnion mg partition (fun _ => i.integrableOn)]
  refine sum_congr rfl fun b _ => ?_
  have inj : Set.InjOn (G b) (S b) := fun x hx y hy eq =>
    (inverse b x hx).symm.trans ((congrArg d eq).trans (inverse b y hy))
  rw [integral_image_eq_integral_abs_deriv_smul (ms b) (der b) inj]
  exact setIntegral_congr_fun (ms b) fun y hy => by
    simp only [inverse b y hy, smul_eq_mul, mul_assoc]

/-- Two independent fair coins X,B. A₁=X. Y(a₁,a₂)=a₂ and L₂
    is constant, so all fixed-action responses are constant. Both
    A₂ schedules agree with B under the observed first action.
    Set A₁ to one and retain A₂'s natural value. -/
theorem naturalSelection :
    let f := fun (_ _ b : Bool) => b
    let g := fun (a x b : Bool) => if a && !x then true else b
    let avg := fun z : Bool → Bool → Bool → Bool =>
      ∑ x : Bool, ∑ b : Bool, if z true x b then (1:ℝ)/4 else 0
    (∀ x b, f x x b = g x x b ∧ f x x b = b) ∧
    avg f = 1/2 ∧ avg g = 3/4 := by
  dsimp
  constructor
  · intro x b; cases x <;> simp
  · norm_num [Fintype.sum_bool]

/-- The outcome is the binary treatment itself, so the effect is
    one. At training features interpolate the observed outcome in
    both arms. Elsewhere predict the action. The two predictions
    agree at every training case, even with propensity one half.
    Under an atomless feature law all unseen predictions are correct. -/
theorem interpolation {I : Type*} [Fintype I] (P : Measure ℝ) [NoAtoms P]
    (x a : I → ℝ) (distinct : Function.Injective x) :
    ∃ m : ℝ → ℝ → ℝ, (∀ᵐ z ∂P, ∀ t, m z t = t) ∧
      ∀ i, let u := m (x i) 1
           let v := m (x i) 0
           u + 2*a i*(a i-u) - (v + 2*(1-a i)*(a i-v)) = 0 := by
  classical
  let m (z t : ℝ) := if h : ∃ i, x i = z then a h.choose else t
  refine ⟨m,?_,?_⟩
  · have h : ∀ᵐ z ∂P, z ∉ Set.range x := by
      simpa [ae_iff] using (Set.finite_range x).measure_zero P
    filter_upwards [h] with z hz t
    exact dif_neg hz
  · intro i
    have h : ∃ j, x j = x i := ⟨i,rfl⟩
    have eq (t : ℝ) : m (x i) t = a i := by
      simp only [m,dif_pos h,distinct h.choose_spec]
    simp [eq]

/-- Contrast decomposition under using the same individual predictions.
    Subtract a fixed reference score by row, retaining paired covariance. -/
theorem pairedSquares {I : Type*} [Fintype I] (x y : I → ℝ) (a b : ℝ) :
    (∑ i, (x i-y i-(a-b))^2) =
      (∑ i, (x i-a)^2) + (∑ i, (y i-b)^2) - 2*∑ i, (x i-a)*(y i-b) := by
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

end TopicsLean.Modified
