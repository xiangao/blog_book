import TopicsLean.WageGap
import TopicsLean.LinFit

open Matrix Finset
namespace TopicsLean.Oaxaca
open LinFit

variable {I G K : Type*} [Fintype I] [Fintype G] [Fintype K]

noncomputable def avg (d : I → Bool) (t : Bool) (n : ℝ) (y : I → ℝ) :=
  (∑ i, if d i = t then y i else 0)/n

noncomputable def profile (X : Matrix I K ℝ) (d : I → Bool) (t : Bool) (n : ℝ) :=
  fun k => avg d t n (fun i => design X i k)

/-- The intercept equation suffices even for a singular arm design. -/
theorem intercept (X : Matrix I K ℝ) (d : I → Bool) (y : I → ℝ)
    (t : Bool) (b : Option K → ℝ) (n : ℝ) (fit : best X d y t b) :
    avg d t n y = profile X d t n ⬝ᵥ b := by
  have h := residual X d y t b fit
  have e : (∑ i, if d i = t then y i else 0) =
      ∑ i, if d i = t then (design X *ᵥ b) i else 0 := by
    rw [← sub_eq_zero,← sum_sub_distrib]
    convert h using 1
    exact sum_congr rfl fun i _ => by split <;> simp
  unfold profile avg
  rw [e]
  change (∑ i, if d i = t then (∑ k, design X i k * b k) else 0)/n = _
  have a (i) : (if d i = t then (∑ k, design X i k * b k) else 0) =
      ∑ k, (if d i = t then design X i k else 0) * b k := by
    split <;> simp_all only [↓reduceIte,zero_mul,sum_const_zero]
  simp_rw [a]
  rw [sum_comm,sum_div,dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul]
  ring

theorem pooled (X : Matrix I K ℝ) (d : I → Bool) (y : I → ℝ)
    (a b : Option K → ℝ) (n₁ n₀ : ℝ) (fit : ∀ u v, loss X d y a b ≤ loss X d y u v) :
    let u := profile X d true n₁
    let v := profile X d false n₀
    avg d true n₁ y - avg d false n₀ y =
      (u-v) ⬝ᵥ a + u ⬝ᵥ b ∧
    avg d true n₁ y - avg d false n₀ y =
      (u-v) ⬝ᵥ (a+b) + v ⬝ᵥ b := by
  obtain ⟨h,k⟩ := (separate X d y a b).mp fit
  have p := WageGap.decomposition _ _ _ _
    _ _ (intercept _ _ _ _ _ n₁ k) (intercept _ _ _ _ _ n₀ h)
  simpa using And.intro p.1 p.2.1

/-- If the control response surface transports, no model for the treated
    regression is needed to identify the decomposition averaged over women.
    q and r are covariate shares for women and men. -/
theorem selection (q r u v f : G → ℝ) (y₁ y₀ : ℝ)
    (obs₁ : y₁ = ∑ j, q j*u j) (obs₀ : y₀ = ∑ j, r j*f j)
    (transport : ∀ j, q j ≠ 0 → f j = v j) :
    y₁-y₀ = (∑ j, (q j-r j)*f j) + ∑ j, q j*(u j-v j) ∧
    (∑ j, (q j-r j)*f j) = (∑ j, q j*v j)-y₀ := by
  have e : (∑ j, q j*f j) = ∑ j, q j*v j := by
    refine sum_congr rfl fun j _ => ?_
    by_cases h : q j = 0
    · simp [h]
    rw [transport j h]
  simp only [obs₁,obs₀,sub_mul,mul_sub,sum_sub_distrib,e]
  exact ⟨by ring,trivial⟩

/-- A single empty cell leaves its counterfactual level unrestricted. -/
theorem unsupported [DecidableEq G] (q r f : G → ℝ) (g : G) (missing : r g = 0)
    (δ : ℝ) :
    let z := fun j => f j + if j = g then δ else 0
    (∀ j, r j ≠ 0 → z j = f j) ∧ (∑ j, q j*z j) = (∑ j, q j*f j) + q g*δ := by
  intro z
  constructor
  · intro j h
    have ne : j ≠ g := by rintro rfl;exact h missing
    simp [z,ne]
  · simp [z,mul_add,sum_add_distrib,mul_ite]

/-- An additive occupation and industry fit fills an empty corner
    using the other three. -/
theorem corner (a b c d : ℝ) :
    (a+c) = (a+d)+(b+c)-(b+d) := by ring

/-- A linear contrast of the fitted log means gives a geometric ratio. -/
theorem percent (y₁ y₀ : ℝ) :
    100 * (Real.exp (y₁-y₀) - 1) =
      100 * ((Real.exp y₁-Real.exp y₀)/Real.exp y₀) := by
  rw [Real.exp_sub,sub_div,div_self (Real.exp_pos _).ne']

theorem averageCancellation (g δ : ℝ) :
    ((g+δ)+(g-δ))/2 = g := by ring

end TopicsLean.Oaxaca
