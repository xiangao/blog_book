-- From Book 2 at 7d995aa. GMethods.lean lines 48–61 and Mediation.lean lines 94–122.
import Mathlib
namespace CausalEconometrics.GMethods
/-- One coefficient in a weighted logistic targeting regression with fixed
offsets. The response may be a fractional pseudo-outcome. -/
theorem targetingScore {I : Type*} [Fintype I] (w y off h : I → ℝ) (e : ℝ) :
    HasDerivAt (fun t => ∑ i, w i * (y i*(off i+t*h i) -
      Real.log (1+Real.exp (off i+t*h i))))
      (∑ i, w i * h i * (y i -
        Real.exp (off i+e*h i)/(1+Real.exp (off i+e*h i)))) e := by
  apply HasDerivAt.sum
  intro i _
  have lin : HasDerivAt (fun t : ℝ => off i+t*h i) (h i) e := by
    simpa using ((hasDerivAt_id e).mul_const (h i)).const_add (off i)
  have nz : 1 + Real.exp (off i+e*h i) ≠ 0 := by positivity
  convert (((lin.const_mul (y i)).sub ((lin.exp.const_add 1).log nz)).const_mul (w i)) using 1
  ring
end CausalEconometrics.GMethods
namespace CausalEconometrics.Mediation
/-- Equations 1–2, with centered observations. The treatment score
from the joint outcome fit and the mediator regression score imply the
reduced-form slope identity without any causal assumptions. -/
theorem fittedPathSum {I : Type*} [Fintype I] (x m y : I → ℝ) (a b c : ℝ)
    (variation : (∑ i, x i ^ 2) ≠ 0)
    (outcomeScore : ∑ i, x i * (y i - a*x i - b*m i) = 0)
    (mediatorScore : ∑ i, x i * (m i - c*x i) = 0) :
    (∑ i, x i*y i)/(∑ i, x i^2) = a+b*c := by
  have outcomeTerm (i : I) : x i * (y i - a*x i - b*m i) =
      x i*y i - a*x i^2 - b*(x i*m i) := by ring
  have mediatorTerm (i : I) : x i * (m i - c*x i) =
      x i*m i - c*x i^2 := by ring
  simp only [outcomeTerm, Finset.sum_sub_distrib, ← Finset.mul_sum] at outcomeScore
  simp only [mediatorTerm, Finset.sum_sub_distrib, ← Finset.mul_sum] at mediatorScore
  apply (div_eq_iff variation).2
  linear_combination outcomeScore + b * mediatorScore

/-- Two structural path models yield identical observed mediators and
outcomes when mediator and outcome disturbances can be correlated.
Shifting the mediator slope transfers effect between paths. -/
theorem observationalPathEquivalence (a b c k x u v : ℝ) :
    let m := c*x+u
    ((a-k*c)*x+(b+k)*m+(v-k*u) = a*x+b*m+v) ∧
    ((a-k*c)+(b+k)*c = a+b*c) ∧
    ((b+k)*c-b*c = k*c) := by
  dsimp
  constructor
  · ring
  constructor <;> ring
end CausalEconometrics.Mediation
