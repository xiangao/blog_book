import TopicsLean.Chow

namespace TopicsLean.SUR
open Finset

def qform (p q r u v : ℝ) := p*u^2 + 2*q*u*v + r*v^2

theorem nonneg (p q r u v : ℝ) (hp : 0 < p) (det : 0 < p*r-q^2) :
    0 ≤ qform p q r u v := by
  have eq : p * qform p q r u v = (p*u + q*v)^2 + (p*r-q^2)*v^2 := by
    unfold qform
    ring
  exact nonneg_of_mul_nonneg_right (by rw [eq]; positivity) hp

variable {I : Type*} [Fintype I]

def objective (p q r : ℝ) (e f : I → ℝ) := ∑ i, qform p q r (e i) (f i)

/-- Under a common design the two OLS residuals e,f are orthogonal to
    both changes in fit u,v. Each GLS competitor increases the weighted
    loss by the nonnegative squared size of those changes. -/
theorem increment (p q r : ℝ) (e f u v : I → ℝ)
    (eu : ∑ i, e i*u i = 0) (ev : ∑ i, e i*v i = 0)
    (fu : ∑ i, f i*u i = 0) (fv : ∑ i, f i*v i = 0) :
    objective p q r (e-u) (f-v) =
      objective p q r e f + objective p q r u v := by
  unfold objective
  calc
    _ = (∑ i, qform p q r (e i) (f i)) + (∑ i, qform p q r (u i) (v i)) -
        (2*p*(∑ i, e i*u i) + 2*q*(∑ i, e i*v i) +
          2*q*(∑ i, f i*u i) + 2*r*(∑ i, f i*v i)) := by
      simp only [Pi.sub_apply,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold qform
      ring
    _ = _ := by rw [eu,ev,fu,fv]; ring

theorem common (p q r : ℝ) (hp : 0 < p) (det : 0 < p*r-q^2)
    (V : Submodule ℝ (I → ℝ)) (e f : I → ℝ)
    (he : ∀ x ∈ V, ∑ i, e i*x i = 0) (hf : ∀ x ∈ V, ∑ i, f i*x i = 0)
    (u v : I → ℝ) (hu : u ∈ V) (hv : v ∈ V) :
    objective p q r e f ≤ objective p q r (e-u) (f-v) := by
  rw [increment _ _ _ _ _ _ _ (he u hu) (he v hv) (hf u hu) (hf v hv)]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => nonneg _ _ _ _ _ hp det)

theorem diagonal (p r : ℝ) (hp : 0 < p) (hr : 0 < r) (e f u v : I → ℝ)
    (he : ∑ i, e i ^ 2 ≤ ∑ i, u i ^ 2) (hf : ∑ i, f i ^ 2 ≤ ∑ i, v i ^ 2) :
    objective p 0 r e f ≤ objective p 0 r u v := by
  simp only [objective,qform,mul_zero,zero_mul,add_zero,sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left he hp.le) (mul_le_mul_of_nonneg_left hf hr.le)

/-- Both equations have two observations. The first has a constant and
    response (0,0). The second has column (1,0) and response (0,2). -/
def exampleLoss (a b : ℝ) := qform 2 1 2 (-a) (-b) + qform 2 1 2 (-a) 2

theorem different (a b : ℝ) :
    0^2 + 0^2 + 0^2 + 2^2 ≤ a^2+a^2+b^2+2^2 ∧
    exampleLoss (4/7) (-2/7) ≤ exampleLoss a b ∧
    exampleLoss (4/7) (-2/7) < exampleLoss 0 0 := by
  refine ⟨by nlinarith [sq_nonneg a,sq_nonneg b],?_,by norm_num [exampleLoss,qform]⟩
  unfold exampleLoss qform
  nlinarith [sq_nonneg (a-4/7),sq_nonneg (a+2*b)]

/-- The restriction on GLS errors is across people. Different marginal
    variances are compatible with a common nondiagonal covariance. -/
theorem unequal : (0:ℝ) < 1*4 - (1/2)^2 ∧ (1:ℝ) ≠ 4 := by norm_num

/-- Four equiprobable rows with regressors x and y in the respective
    equations. At zero slopes the errors are xy and x+xy. The two own
    moments vanish. The cross moment E[x u₂] is one. -/
noncomputable def mean4 (f : ℝ → ℝ → ℝ) := (f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1)) / 4

theorem moments :
    mean4 (fun x y => x*y) = 0 ∧ mean4 (fun x y => x+x*y) = 0 ∧
    mean4 (fun x y => x*(x*y)) = 0 ∧ mean4 (fun x y => y*(x+x*y)) = 0 ∧
    mean4 (fun x y => x*(x+x*y)) = 1 ∧
    mean4 (fun x y => (x*y)^2) = 1 ∧ mean4 (fun x y => (x+x*y)^2) = 2 ∧
    mean4 (fun x y => (x*y)*(x+x*y)) = 1 := by
  norm_num [mean4]

/-- Precision (2,-1;-1,1) is the inverse of the unconditional error
    covariance. The population minima differ even with this weighting. -/
theorem ownInsufficient (a b : ℝ) :
    mean4 (fun x y => (x*y-a*x)^2 + (x+x*y-b*y)^2) = 3 + a^2 + b^2 ∧
    mean4 (fun x y => qform 2 (-1) 1 (x*y-a*x) (x+x*y-b*y)) =
      3/2 + 2*(a+1/2)^2 + b^2 := by
  unfold mean4 qform
  constructor <;> ring

end TopicsLean.SUR
