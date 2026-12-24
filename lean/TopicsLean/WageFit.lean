import TopicsLean.ScoreWeights
import TopicsLean.WageGap

namespace TopicsLean.WageFit
open Matrix Finset EconometricsGuide.OLS
open scoped Matrix

variable {I K : Type*} [Fintype I] [Fintype K]

/-- A contrast of fitted means with a fixed target profile. -/
theorem variance (X : Matrix I K ℝ) (m z : K → ℝ)
    (dual : Xᵀ *ᵥ (X *ᵥ z) = m) :
    ∑ i, (X *ᵥ z) i ^ 2 = m ⬝ᵥ z := by
  simp_rw [sq]
  change (X *ᵥ z) ⬝ᵥ (X *ᵥ z) = _
  rw [dotProduct_mulVec,← mulVec_transpose,dual]

/-- Fixed design homoscedastic covariance. The two arm prediction
    variances add when the two sets of weights have disjoint support. -/
theorem difference (u v : I → ℝ) (s : ℝ) (disjoint : ∀ i, u i * v i = 0) :
    s * (∑ i, (u i-v i)^2) = s * (∑ i, u i^2) + s * (∑ i, v i^2) := by
  rw [← mul_add,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [sub_sq,mul_assoc,disjoint];ring

theorem reconstruction (X : Matrix I K ℝ) (m z b : K → ℝ) (y : I → ℝ)
    (fit : ∀ c, ssr X y b ≤ ssr X y c) (dual : Xᵀ *ᵥ (X *ᵥ z) = m) :
    m ⬝ᵥ b = (X *ᵥ z) ⬝ᵥ y ∧ m ⬝ᵥ z = ∑ i, (X *ᵥ z) i ^ 2 :=
  ⟨(ScoreWeights.full X m z b y fit dual).2.symm,(variance X m z dual).symm⟩

/-- The contribution from one block of covariates can be read
    directly from the intercept-normalized model with group 0 as reference. -/
theorem partition (x y b : K → ℝ) (S : Finset K) [DecidableEq K] :
    (x-y) ⬝ᵥ b = (∑ i ∈ S, (x i-y i)*b i) + ∑ i ∈ Sᶜ, (x i-y i)*b i :=
  (sum_add_sum_compl S (fun i => (x i-y i)*b i)).symm

/-- Changing the control fit in cells with no observed controls has
    the exact same impact on standardized and augmented ATT estimates. -/
theorem sensitivity (a y w b u : I → ℝ) (δ r : ℝ)
    (missing : ∀ i, (1-a i)*u i = 0) :
    (∑ i, (a i-(1-a i)*w i)*(y i-(b i+δ*u i)))/r -
      (∑ i, (a i-(1-a i)*w i)*(y i-b i))/r =
      -δ*(∑ i, a i*u i)/r := by
  rw [← sub_div,← sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by linear_combination δ * w i * missing i

end TopicsLean.WageFit
