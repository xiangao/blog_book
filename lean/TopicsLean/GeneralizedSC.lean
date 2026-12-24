import TopicsLean.Panel
import TopicsLean.Synthetic

namespace TopicsLean.Placebo
open Finset
noncomputable section

open Panel
variable {I T K : Type*} [Fintype I] [Fintype T] [Fintype K]

/-- Conditioning on fitted time components and covariate slopes, the
    additive fit for a treated unit estimates its intercept on pre dates. -/
theorem interceptFit [Nonempty T] (u : T → ℝ) (b : ℝ) :
    (∑ t, (u t-b)^2) = (∑ t, (u t-avg u)^2) + Fintype.card T*(avg u-b)^2 := by
  have e (t : T) : (u t-b)^2 = (u t-avg u)^2 +
      (u t-avg u)*(2*(avg u-b)) + (avg u-b)^2 := by ring
  simp only [e,sum_add_distrib,orthogonal,sum_const,card_univ,nsmul_eq_mul,add_zero]

theorem fittedPre [Nonempty T] (u : I → T → ℝ) (q : I → ℝ) :
    ∑ t, ∑ i, q i*(u i t-avg (u i)) = 0 := by
  rw [sum_comm]
  simp only [← mul_sum,centered,mul_zero,sum_const_zero]

/-- With no interactive factors the average estimate equals the
    post-minus-pre change in the adjusted treated-minus-control gap. -/
theorem adjustedChange [Nonempty T] (u : I → T → ℝ) (v : I → ℝ)
    (q : I → ℝ) :
    ∑ i, q i*(v i-avg (u i)) =
    (∑ i, q i*v i) - avg (fun t => ∑ i, q i*u i t) := by
  simp only [avg,mul_sub,sum_sub_distrib,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset T))]

/-- The part of a post-treatment estimate attributable to an unmodeled
    factor is its change from the pre mean times the unit loading. -/
theorem postMiss [Nonempty T] (a δ τ : ℝ) (f : T → K → ℝ)
    (g l : K → ℝ) (e : T → ℝ) :
    a+dotProduct g l+δ+τ - avg (fun t => a+dotProduct (f t) l+e t) =
    τ + dotProduct (fun k => g k-avg (fun t => f t k)) l + (δ-avg e) := by
  have hn : (Fintype.card T : ℝ) ≠ 0 := by positivity
  have z : (∑ t, dotProduct (f t) l) = ∑ k, (∑ t, f t k)*l k := by
    simp only [dotProduct,sum_mul]
    rw [sum_comm]
  simp only [avg,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,z]
  simp only [dotProduct,sub_mul,sum_sub_distrib,div_mul_eq_mul_div,← sum_div]
  field_simp
  ring

/-- With factors included the first-order equations use all columns of
    the pre-period design, including the intercept when present. -/
theorem loadingEquation (u : T → ℝ) (F : T → K → ℝ) (b : K → ℝ)
    (opt : ∀ c : K → ℝ, ∑ t, (u t-dotProduct (F t) b)^2 ≤
      ∑ t, (u t-dotProduct (F t) c)^2) (z : K → ℝ) :
    ∑ t, dotProduct (F t) z*(u t-dotProduct (F t) b) = 0 := by
  have e := Synthetic.directional (fun (_ : Unit) (_ : T) => 1)
    (fun _ t => u t - dotProduct (F t) b) (fun _ t => dotProduct (F t) z)
  simp only [Fintype.sum_unique,one_mul] at e
  apply e
  intro a
  have h := opt (b+a • z)
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,← sub_sub] at h
  exact h

theorem covarianceSE {B : Type*} [Fintype B] (x : B → T → ℝ) (q : T → ℝ) :
    (∑ i, (∑ t, q t*(x i t-avg (fun j => x j t)))^2) =
    ∑ t, ∑ s, q t*(∑ i, (x i t-avg (fun j => x j t))*(x i s-avg (fun j => x j s)))*q s := by
  simpa using Synthetic.signalVariance (fun _ : B => 1) q
    (fun i t => x i t-avg (fun j => x j t)) (fun _ => 0) (by simp)

theorem zeroChosen (loss : ℕ → ℝ) (r : ℕ) (se : ℝ)
    (h : loss 0 - loss r ≤ se) :
    IsLeast {k : ℕ | loss k ≤ loss r + se} 0 := by
  exact ⟨show loss 0 ≤ loss r+se by linarith, fun k _ => Nat.zero_le k⟩

end
end TopicsLean.Placebo
