import TopicsLean.Synthetic
import TopicsLean.OLSBase
namespace TopicsLean.Synthetic
open Finset EconometricsGuide.OLS
open scoped Matrix
variable {I T : Type*} [Fintype I] [Fintype T]

/-- Stack the weighted rows, including zero rows. Coefficients are
    indexed by units, dates and a single treatment column. -/
theorem attained (u D : I → ℝ) (v P : T → ℝ) (Y : I → T → ℝ) (κ : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ t, 0 ≤ v t) :
    ∃ a b τ, ∀ a' b' τ', loss u v D P Y a b τ κ ≤ loss u v D P Y a' b' τ' κ := by
  classical
  let w := fun i t => Real.sqrt (u i * v t)
  let X : Matrix (I × T) (I ⊕ T ⊕ Unit) ℝ := Matrix.of fun p j =>
    w p.1 p.2 * Sum.elim (fun i => if i=p.1 then κ else 0)
      (Sum.elim (fun t => if t=p.2 then 1 else 0) (fun _ => D p.1*P p.2)) j
  let y := fun p : I × T => w p.1 p.2 * Y p.1 p.2
  let map := fun (a : I → ℝ) (b : T → ℝ) (τ : ℝ) => Sum.elim a (Sum.elim b (fun _ : Unit => τ))
  have eq (a b τ) : ssr X y (map a b τ) = loss u v D P Y a b τ κ := by
    rw [ssr,dotProduct,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
    have fit : (X *ᵥ map a b τ) (i,t) = w i t * (κ*a i + b t + τ*D i*P t) := by
      simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,map,X,mul_ite,ite_mul]
      ring
    simp only [Pi.sub_apply,fit,y,← sq,← mul_sub,mul_pow,w,
      Real.sq_sqrt (mul_nonneg (hu i) (hv t))]
    ring
  obtain ⟨c,h⟩ := exists_minimizer X y
  let a := fun i => c (.inl i)
  let b := fun t => c (.inr (.inl t))
  let τ := c (.inr (.inr ()))
  have unpack : map a b τ = c := by
    funext j
    rcases j with i|t|k <;> rfl
  refine ⟨a,b,τ,fun a' b' τ' => ?_⟩
  rw [← eq,← eq,unpack]
  exact h _

/-- The global intercept is absorbed by the date effects, and their
    individual levels are not unique. -/
theorem redundant (u D : I → ℝ) (v P : T → ℝ) (Y : I → T → ℝ)
    (a : I → ℝ) (b : T → ℝ) (τ κ c : ℝ) :
    loss u v D P Y (fun i => a i+c) (fun t => b t-κ*c) τ κ =
      loss u v D P Y a b τ κ := by
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring

end TopicsLean.Synthetic
