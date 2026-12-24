import Mathlib

namespace TopicsLean.Interactions

def index (a b c d x y : ℝ) := a + b*x + c*y + d*x*y

/-- Chapter 1, equations 1, 2 and 9. All four binary cells determine
    the four coefficients, and any four means give such a model. -/
theorem fourCells (a b c d m00 m10 m01 m11 : ℝ) :
    (index a b c d 0 0 = m00 ∧ index a b c d 1 0 = m10 ∧
     index a b c d 0 1 = m01 ∧ index a b c d 1 1 = m11) ↔
    (a = m00 ∧ b = m10-m00 ∧ c = m01-m00 ∧
     d = (m11-m10)-(m01-m00)) := by
  simp only [index, mul_zero, mul_one, add_zero]
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> refine ⟨h₁,?_,?_,?_⟩ <;> linarith

/-- Chapter 1, equation 10. The reference points need not be means. -/
theorem recenter (a b c d x y u v : ℝ) :
    index (index a b c d u v) (b+d*v) (c+d*u) d (x-u) (y-v) =
      index a b c d x y := by unfold index; ring

/-- The same reparameterization backwards. This gives equality of the
    two prediction spaces even on a rank-deficient sample. -/
theorem uncenter (a b c d x y u v : ℝ) :
    index (index a b c d (-u) (-v)) (b-d*v) (c-d*u) d x y =
      index a b c d (x-u) (y-v) := by unfold index; ring

/-- Chapter 2, equation 2. -/
theorem slope (a b c d x y : ℝ) :
    HasDerivAt (fun t => index a b c d t y) (b+d*y) x := by
  convert (((hasDerivAt_const x a).add ((hasDerivAt_id' x).const_mul b)).add_const
    (c*y)).add (((hasDerivAt_id' x).const_mul d).mul_const y) using 1
  ring

theorem linearInteraction (a b c d x y : ℝ) :
    HasDerivAt (fun s => deriv (fun t => index a b c d t s) x) d y := by
  simp_rw [(slope a b c d x _).deriv]
  simpa using (((hasDerivAt_id' y).const_mul d).const_add b)

/-- Chapter 2, equation 5. Only the inverse link needs derivatives.
    The first derivative is specified everywhere, its derivative only
    at the index being evaluated. -/
theorem mixedPartial (G G' : ℝ → ℝ) (a b c d x y g'' : ℝ)
    (h : ∀ z, HasDerivAt G (G' z) z)
    (h₂ : HasDerivAt G' g'' (index a b c d x y)) :
    HasDerivAt (fun s => deriv (fun t => G (index a b c d t s)) x)
      (d*G' (index a b c d x y) + (b+d*y)*(c+d*x)*g'') y := by
  have first (s : ℝ) : deriv (fun t => G (index a b c d t s)) x =
      G' (index a b c d x s)*(b+d*s) :=
    ((h _).comp x (slope a b c d x s)).deriv
  have inner : HasDerivAt (fun s => index a b c d x s) (c+d*x) y := by
    simpa [index] using ((((hasDerivAt_id' y).const_mul c).const_add (a+b*x)).add
      ((hasDerivAt_id' y).const_mul (d*x)))
  simp_rw [first]
  convert (h₂.comp y inner).mul (((hasDerivAt_id' y).const_mul d).const_add b) using 1
  simp only [Function.comp_apply]
  ring

/-- On the log link, the response can have a nonzero mixed derivative
    when the product coefficient is zero. At the origin it equals one. -/
theorem curvatureExample :
    HasDerivAt (fun s => deriv (fun t => Real.exp (index 0 1 1 0 t s)) 0) 1 0 := by
  simpa [index] using mixedPartial Real.exp Real.exp 0 1 1 0 0 0
    (Real.exp (index 0 1 1 0 0 0)) Real.hasDerivAt_exp (Real.hasDerivAt_exp _)

end TopicsLean.Interactions
