import TopicsLean.Matching
import TopicsLean.Cluster

namespace TopicsLean.MatchedContrast
open Finset MeasureTheory

variable {T C K : Type*} [Fintype T] [Fintype C] [Fintype K]

/-- A normalized arm mean of an affine prediction. -/
theorem level (w : T → ℝ) (x : T → K → ℝ) (a : ℝ) (b : K → ℝ)
    (one : ∑ i, w i = 1) :
    ∑ i, w i * (a + ∑ k, b k*x i k) = a + ∑ k, b k * ∑ i, w i*x i k := by
  simp only [mul_add,sum_add_distrib,← sum_mul,one,one_mul]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- The difference between the adjusted and unadjusted ATT estimates is
    minus the covariate gaps times the fitted control slopes. Both sets
    of weights here sum to one. -/
theorem correction (w : T → ℝ) (r : C → ℝ) (y f : T → ℝ) (z : C → ℝ)
    (x : T → K → ℝ) (u : C → K → ℝ) (a : ℝ) (b : K → ℝ)
    (one : ∑ i, w i = 1) (two : ∑ j, r j = 1)
    (treat : ∑ i, w i*(y i-f i) = 0)
    (ctrl : ∑ j, r j*(z j-(a+∑ k, b k*u j k)) = 0) :
    (∑ i, w i*(f i-(a+∑ k, b k*x i k))) - ((∑ i, w i*y i)-(∑ j, r j*z j)) =
      -∑ k, b k*((∑ i, w i*x i k)-(∑ j, r j*u j k)) := by
  rw [Matching.standardized _ _ _ _ treat]
  simp only [mul_sub,sum_sub_distrib,sub_eq_zero] at ctrl
  simp only [mul_sub,sum_sub_distrib,ctrl,level _ _ _ _ one,level _ _ _ _ two]
  ring

/-- If the control regression has a conditional mean error e and the
    fitted target uses control prediction weights v, only imbalance
    in e survives exact reproduction of all fitted features. -/
theorem bias (w : T → ℝ) (v : C → ℝ)
    (x : T → K → ℝ) (u : C → K → ℝ) (a : ℝ) (b : K → ℝ)
    (μ m e : T → ℝ) (ν h : C → ℝ)
    (mass : ∑ i, w i = ∑ j, v j)
    (bal : ∀ k, ∑ i, w i*x i k = ∑ j, v j*u j k)
    (t : ∀ i, m i = a + (∑ k, b k*x i k) + e i)
    (c : ∀ j, ν j = a + (∑ k, b k*u j k) + h j) :
    ((∑ i, w i*μ i)-(∑ j, v j*ν j)) - (∑ i, w i*(μ i-m i)) =
      (∑ i, w i*e i)-(∑ j, v j*h j) := by
  have l := CausalEconometrics.Matching.balanceAffineOutcome w v x u a b mass bal
  simp only [t,c,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at l ⊢
  linarith

/-- Given the observed design, signed prediction weights correspond
    to a linear estimator. No independence across outcomes is needed
    for this expectation identity. -/
theorem expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : T → Ω → ℝ) (Z : C → Ω → ℝ) (w : T → ℝ) (v : C → ℝ)
    (iy : ∀ i, Integrable (Y i) P) (iz : ∀ j, Integrable (Z j) P) :
    (∫ ω, (∑ i, w i*Y i ω)-(∑ j, v j*Z j ω) ∂P) =
      (∑ i, w i*∫ ω, Y i ω ∂P)-(∑ j, v j*∫ ω, Z j ω ∂P) := by
  have hy (i) (_ : i ∈ univ) := (iy i).const_mul (w i)
  have hz (j) (_ : j ∈ univ) := (iz j).const_mul (v j)
  rw [integral_sub (integrable_finset_sum _ hy) (integrable_finset_sum _ hz),
      integral_finset_sum _ hy,integral_finset_sum _ hz]
  simp only [integral_const_mul]

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Multiply the row score by the contrast's inverse Gram direction
    before or after summing within subclasses. -/
theorem cluster (g : T → G) (score : T → K → ℝ) (d : K → ℝ) :
    (∑ j, Cluster.total g (fun i => ∑ k, score i k*d k) j ^ 2) =
    ∑ j, (∑ k, (Cluster.total g (fun i => score i k) j)*d k)^2 := by
  apply sum_congr rfl
  intro j _
  congr 1
  unfold Cluster.total
  simp_rw [sum_mul]
  rw [sum_comm (s := (univ : Finset K))]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

/-- Two possible pairings of the same score contributions, evaluated
    at a fixed fit. Regrouping can change the variance estimate. -/
theorem grouping :
    let r : Fin 4 → ℝ := ![1,1,-1,-1]
    let a : Fin 4 → Bool := ![true,true,false,false]
    let b : Fin 4 → Bool := ![true,false,true,false]
    (∑ i, r i) = 0 ∧ (∑ j, Cluster.total a r j ^ 2) = 8 ∧
      (∑ j, Cluster.total b r j ^ 2) = 0 := by
  norm_num [Cluster.total,Fin.sum_univ_succ,Fintype.sum_bool]

end TopicsLean.MatchedContrast
