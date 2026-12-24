import Mathlib

-- From EconometricsLean/Weights.lean, Book 1. Keep copies local.
namespace EconometricsGuide.Weights
/-- Within one stratum, consistency, overlap and conditional mean
exchangeability identify the effect for both treatment groups by the same
observed contrast. The finite distribution q is conditional on the stratum. -/
theorem stratumCausalContrast {ι : Type*} [Fintype ι]
    (q D Y Y₀ Y₁ : ι → ℝ) (p : ℝ) (treated : 0 < p) (control : p < 1)
    (binary : ∀ i, D i = 0 ∨ D i = 1)
    (observed : ∀ i, Y i = D i*Y₁ i+(1-D i)*Y₀ i)
    (ex₁ : ∑ i, q i*D i*Y₁ i = p*(∑ i, q i*Y₁ i))
    (ex₀ : ∑ i, q i*D i*Y₀ i = p*(∑ i, q i*Y₀ i)) :
    let diff := (∑ i, q i*D i*Y i)/p - (∑ i, q i*(1-D i)*Y i)/(1-p)
    diff = (∑ i, q i*D i*(Y₁ i-Y₀ i))/p ∧
      diff = (∑ i, q i*(1-D i)*(Y₁ i-Y₀ i))/(1-p) := by
  intro diff
  have obs₁ (i) : q i*D i*Y i = q i*D i*Y₁ i := by
    rw [observed]; rcases binary i with h | h <;> simp [h]
  have obs₀ (i) : q i*(1-D i)*Y i = q i*(1-D i)*Y₀ i := by
    rw [observed]; rcases binary i with h | h <;> simp [h]
  have comp (y : ι → ℝ) (ex : ∑ i, q i*D i*y i = p*(∑ i, q i*y i)) :
      ∑ i, q i*(1-D i)*y i = (1-p)*(∑ i, q i*y i) := by
    have eqn (i) : q i*(1-D i)*y i = q i*y i-q i*D i*y i := by ring
    simp only [eqn,Finset.sum_sub_distrib,ex]
    ring
  dsimp only [diff]
  have delta (w : ι → ℝ) : (∑ i, w i*(Y₁ i-Y₀ i)) = (∑ i, w i*Y₁ i)-(∑ i, w i*Y₀ i) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
  simp only [obs₁,obs₀,delta (fun i => q i*D i),delta (fun i => q i*(1-D i)),ex₁,ex₀,comp Y₁ ex₁,comp Y₀ ex₀]
  constructor <;> field_simp [treated.ne', (sub_pos.mpr control).ne'] <;> ring

end EconometricsGuide.Weights

-- From CausalEconometricsLean/ShiftShare.lean, Book 2, 7d995aa.
namespace CausalEconometrics.ShiftShare

/-- Share-weighted regional moments aggregate equivalently at shock level.
The regional variable can be a residualized outcome or treatment. -/
theorem shockMoment {L K : Type*} [Fintype L] [Fintype K]
    (s : L → K → ℝ) (g : K → ℝ) (v : L → ℝ) :
    (∑ l, (∑ k, s l k * g k) * v l) =
      ∑ k, g k * ∑ l, s l k * v l := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The sum of reduced-form contributions is defined for a relevant
aggregate instrument, even when an individual share has no first stage. -/
theorem reducedFormContributions {K : Type*} [Fintype K] (g r f : K → ℝ)
    (relevance : (∑ k, g k*f k) ≠ 0) :
    (∑ k, g k*f k / (∑ j, g j*f j)) = 1 ∧
    (∑ k, g k*r k / (∑ j, g j*f j)) = (∑ k, g k*r k)/(∑ k, g k*f k) := by
  simp only [← Finset.sum_div, div_self relevance, and_self]

/-- Equations 3 and 6 for individually relevant shares. -/
theorem rotemberg {K : Type*} [Fintype K] (g r f : K → ℝ)
    (hf : ∀ k, f k ≠ 0) (relevance : (∑ k, g k*f k) ≠ 0) :
    (∑ k, (g k*f k/(∑ j, g j*f j))*(r k/f k)) =
      (∑ k, g k*r k)/(∑ j, g j*f j) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  field_simp [hf k, relevance]
  ring

end CausalEconometrics.ShiftShare
