module
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
namespace TopicsSampling.Tilt

variable {X A Y : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y]
    {P : Measure X} [IsProbabilityMeasure P]
    {π q : Kernel X A} [IsMarkovKernel π] [IsMarkovKernel q]

omit [IsMarkovKernel q] in
/-- The tilt may depend on baseline and dose. The same statement
    applies with the side indicator included in baseline. -/
theorem overlap (f : X → A → ℝ) (law : ∀ᵐ x ∂P, q x = (π x).tilted (f x)) :
    P ⊗ₘ q ≪ P ⊗ₘ π := by
  apply Measure.AbsolutelyContinuous.rfl.compProd
  filter_upwards [law] with x hx
  rw [hx]
  exact tilted_absolutelyContinuous _ _

/-- The outcome law K is invariant under the intervention. The mean
    m need only agree with the regression on the observed joint law. -/
theorem target (K : Kernel (X × A) Y) [IsMarkovKernel K] (y : Y → ℝ)
    (m : X × A → ℝ) (f : X → A → ℝ)
    (law : ∀ᵐ x ∂P, q x = (π x).tilted (f x))
    (reg : ∀ᵐ z ∂(P ⊗ₘ π), m z = ∫ u, y u ∂K z)
    (i : Integrable y (K ∘ₘ (P ⊗ₘ q))) :
    (∫ u, y u ∂K ∘ₘ (P ⊗ₘ q)) = ∫ x, ∫ a, m (x,a) ∂q x ∂P := by
  rw [Measure.comp_eq_comp_const_apply] at i ⊢
  have e := (overlap f law).ae_le reg
  have j : Integrable m (P ⊗ₘ q) := i.integral_comp.congr (EventuallyEq.symm e)
  rw [Kernel.integral_comp i,Kernel.const_apply,← Measure.integral_compProd j]
  exact integral_congr_ae (EventuallyEq.symm e)

theorem untilted (π : Kernel X A) [IsMarkovKernel π] (x : X) (a : A → ℝ) :
    (π x).tilted (fun u => 0*a u) = π x := by
  simp only [zero_mul]
  exact tilted_zero _

end TopicsSampling.Tilt
