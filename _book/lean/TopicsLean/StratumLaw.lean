import TopicsLean.Regression
import TopicsLean.Strata

namespace TopicsLean.StratumLaw
open Finset

variable {S I : Type*} [Fintype S] [Fintype I]

/-- The inner masses are conditional on the stratum. Exchangeability
    of each potential mean suffices. Zero-mass strata can be dropped. -/
theorem gformula (q p : S → ℝ) (m d y y₀ y₁ : S → I → ℝ)
    (binary : ∀ s i, d s i = 0 ∨ d s i = 1)
    (obs : ∀ s i, y s i = d s i*y₁ s i + (1-d s i)*y₀ s i)
    (overlap : ∀ s, 0 < p s ∧ p s < 1)
    (e₁ : ∀ s, ∑ i, m s i*d s i*y₁ s i = p s*(∑ i, m s i*y₁ s i))
    (e₀ : ∀ s, ∑ i, m s i*d s i*y₀ s i = p s*(∑ i, m s i*y₀ s i)) :
    (∑ s, q s * ∑ i, m s i*(y₁ s i-y₀ s i)) =
      ∑ s, q s * ((∑ i, m s i*d s i*y s i)/p s -
        (∑ i, m s i*(1-d s i)*y s i)/(1-p s)) := by
  apply sum_congr rfl
  intro s _
  exact congrArg (q s * ·) (randomizedContrast _ _ _ _ _ _
    (overlap s).1 (overlap s).2 (binary s) (obs s) (e₁ s) (e₀ s)).symm

/-- Conditional mean squared prediction error, omitting the conditional
    outcome variance which is independent of the fitted parameters. -/
def loss (q p y₀ y₁ a : S → ℝ) (b : ℝ) :=
  ∑ s, q s*(p s*(y₁ s-a s-b)^2+(1-p s)*(y₀ s-a s)^2)

def fits (V : Submodule ℝ (S → ℝ)) (q p y₀ y₁ a : S → ℝ) (b : ℝ) :=
  a ∈ V ∧ ∀ c ∈ V, ∀ t, loss q p y₀ y₁ a b ≤ loss q p y₀ y₁ c t

def projects (V : Submodule ℝ (S → ℝ)) (q p f : S → ℝ) :=
  f ∈ V ∧ ∀ c ∈ V, ∑ s, q s*(p s-f s)*c s = 0

def variance (p : ℝ) := p*(1-p)
def residual (p f : ℝ) := variance p + (p-f)^2
def cross (p f y₀ y₁ : ℝ) :=
  variance p*(y₁-y₀)+(p-f)*(p*y₁+(1-p)*y₀)

theorem residualized (p f u v : ℝ) :
    residual p f = p*(1-f)^2 + (1-p)*f^2 ∧
    cross p f u v = p*(1-f)*v - (1-p)*f*u := by
  unfold residual cross variance
  constructor <;> ring

/-- Move the treatment coefficient by t and the other fit by -t f.
    The linear coefficient reduces to the residual-outcome moment. -/
theorem move (V : Submodule ℝ (S → ℝ)) (q p f y₀ y₁ a : S → ℝ) (b t : ℝ)
    (proj : projects V q p f) (ha : a ∈ V) :
    loss q p y₀ y₁ (a - t • f) (b+t) = loss q p y₀ y₁ a b +
      t^2*(∑ s, q s*residual (p s) (f s)) -
      2*t*((∑ s, q s*cross (p s) (f s) (y₀ s) (y₁ s)) -
        b*(∑ s, q s*residual (p s) (f s))) := by
  have e := proj.2 a ha
  have l := proj.2 f proj.1
  have z : -(2*t)*((∑ s, q s*(p s-f s)*a s)+b*(∑ s, q s*(p s-f s)*f s)) = 0 := by
    rw [e,l,mul_zero,add_zero,mul_zero]
  rw [← add_zero (loss _ _ _ _ (a-t • f) _),← z]
  simp only [loss,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,residual,cross,variance]
  ring

theorem formula {V : Submodule ℝ (S → ℝ)} {q p f y₀ y₁ a : S → ℝ} {b : ℝ}
    (proj : projects V q p f) (fit : fits V q p y₀ y₁ a b)
    (rank : 0 < ∑ s, q s*residual (p s) (f s)) :
    b = (∑ s, q s*cross (p s) (f s) (y₀ s) (y₁ s)) /
      ∑ s, q s*residual (p s) (f s) := by
  let R := ∑ s, q s*residual (p s) (f s)
  let T := ∑ s, q s*cross (p s) (f s) (y₀ s) (y₁ s)
  let z := T-b*R
  have inc := fit.2 _ (V.sub_mem fit.1 (V.smul_mem (z/R) proj.1)) (b+z/R)
  rw [move _ _ _ _ _ _ _ _ _ proj fit.1] at inc
  have h : 0 ≤ (z/R)^2*R-2*(z/R)*z := by
    rw [add_sub_assoc] at inc
    exact le_of_add_le_add_left (by simpa only [add_zero] using inc :
      loss q p y₀ y₁ a b + 0 ≤ loss q p y₀ y₁ a b + ((z/R)^2*R-2*(z/R)*z))
  have hr : 0 < R := rank
  have hh : 0 ≤ -z^2/R := by
    convert h using 1
    field_simp
    ring
  have hz : z = 0 := by nlinarith [(le_div_iff₀ hr).mp hh]
  exact (eq_div_iff rank.ne').mpr (sub_eq_zero.mp hz).symm

theorem exactShare {V : Submodule ℝ (S → ℝ)} {q p y₀ y₁ a : S → ℝ} {b : ℝ}
    (inSpan : p ∈ V) (fit : fits V q p y₀ y₁ a b)
    (rank : 0 < ∑ s, q s*variance (p s)) :
    b = (∑ s, q s*variance (p s)*(y₁ s-y₀ s)) / ∑ s, q s*variance (p s) := by
  have pr : projects V q p p := ⟨inSpan,by simp⟩
  simpa [cross,residual,mul_assoc] using formula pr fit (by simpa [residual] using rank)

/-- When baseline means are in the control space and effects are
    constant, the projection need not reproduce the propensity. -/
theorem parallel {V : Submodule ℝ (S → ℝ)} {q p f y₀ a : S → ℝ} {b τ : ℝ}
    (proj : projects V q p f) (base : y₀ ∈ V)
    (fit : fits V q p y₀ (fun s => y₀ s+τ) a b)
    (rank : 0 < ∑ s, q s*residual (p s) (f s)) : b = τ := by
  have term (s : S) : q s*cross (p s) (f s) (y₀ s) (y₀ s+τ) =
      τ*(q s*residual (p s) (f s)) + q s*(p s-f s)*y₀ s + τ*(q s*(p s-f s)*f s) := by
    unfold cross residual variance
    ring
  rw [formula proj fit rank]
  simp only [term,sum_add_distrib,← mul_sum,proj.2 y₀ base,proj.2 f proj.1,
    mul_zero,add_zero,mul_div_cancel_right₀ _ rank.ne']

theorem constant (q v : S → ℝ) (τ : ℝ) (rank : (∑ s, q s*v s) ≠ 0) :
    (∑ s, q s*v s*τ)/(∑ s, q s*v s) = τ := by
  rw [← sum_mul,mul_div_cancel_left₀ _ rank]

theorem peak (p : ℝ) :
    variance p ≤ 1/4 ∧ (variance p = 1/4 ↔ p = 1/2) := by
  unfold variance
  constructor
  · nlinarith [sq_nonneg (p-1/2)]
  · constructor <;> intro h <;> nlinarith

/-- At X = -1,0,1, p = 1/4,3/4,1/4, both arms overlap.
    Baseline Y(0) = p, Y(1) = p+2. The best linear treatment fit
    with an intercept is constant. The misspecified OLS target is 78/35. -/
theorem misspecified :
    let p : Fin 3 → ℝ := ![1/4,3/4,1/4]
    let x : Fin 3 → ℝ := ![-1,0,1]
    let f : ℝ := 5/12
    (∀ i, 0 < p i ∧ p i < 1) ∧ (∑ i, (p i-f)) = 0 ∧
    (∑ i, x i*(p i-f)) = 0 ∧
    (∑ i, cross (p i) f (p i) (p i+2))/(∑ i, residual (p i) f) = 78/35 ∧
      (78:ℝ)/35 > 2 := by
  intro p x f
  constructor
  · intro i; fin_cases i <;> norm_num [p]
  · norm_num [p,x,f,cross,residual,variance,Fin.sum_univ_succ]

/-- The opposite diagnostic error. With equal masses the intercept
    and X projection predicts 1/3 everywhere, despite deterministic D. -/
theorem hidden :
    let p : Fin 3 → ℝ := ![0,1,0]
    let x : Fin 3 → ℝ := ![-1,0,1]
    (∑ i, (p i-1/3)) = 0 ∧ (∑ i, x i*(p i-1/3)) = 0 ∧
      (∀ i, p i = 0 ∨ p i = 1) ∧ (0:ℝ) < 1/3 ∧ (1:ℝ)/3 < 1 := by
  norm_num [Fin.sum_univ_succ]
  intro i; fin_cases i <;> norm_num

theorem noMixture (w : ℝ) :
    (158:ℝ)/77 ≠ w*(14/5)+(1-w)*(14/5) ∧
    ¬∃ a b : ℝ, a+b*(1/2)=1 ∧ a+b*(1/10)=4 ∧ a+b*(9/10)=4 := by
  constructor
  · intro h; linarith
  · rintro ⟨a,b,h,l,r⟩; linarith

end TopicsLean.StratumLaw
