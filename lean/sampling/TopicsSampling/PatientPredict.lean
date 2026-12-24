module
public import TopicsSampling.OrdinalLaw
public import Mathlib.Probability.CondVar

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real TopicsSampling.Ordinal
namespace TopicsSampling.Patient
noncomputable section

variable {Ω : Type*} {G : MeasurableSpace Ω} [M : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

/-- Mix a conditionally Gaussian prediction over any posterior, including
    the empirical measure of the retained draws. Marginal quantiles invert
    this mixture, with a separate SD at every draw. -/
theorem predict (m s : Ω → ℝ) (hm : Measurable m) (hs : Measurable s)
    (pos : ∀ᵐ w ∂P, 0 < s w) (x : ℝ) :
    (P.prod normal).real {z | m z.1+s z.1*z.2 ≤ x} =
      ∫ w, Φ ((x-m w)/s w) ∂P := by
  let E := {z : Ω × ℝ | m z.1+s z.1*z.2 ≤ x}
  have h : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator_one h]
  erw [integral_prod _ ((integrable_const (1:ℝ)).indicator h)]
  apply integral_congr_ae
  filter_upwards [pos] with w hw
  have eq : (fun y => E.indicator (1 : Ω × ℝ → ℝ) (w,y)) =
      (Iic ((x-m w)/s w)).indicator 1 := by
    funext y
    simp only [E,indicator,mem_ofPred_eq,mem_Iic,Pi.one_apply,le_div_iff₀ hw,
      le_sub_iff_add_le,mul_comm y,add_comm (m w)]
  erw [eq,integral_indicator_one measurableSet_Iic]
  rfl

theorem variance (g : G ≤ M) (Y m v : Ω → ℝ) (sq : MemLp Y 2 P)
    (loc : P[Y | G] =ᵐ[P] m) (noise : Var[Y;P | G] =ᵐ[P] v) :
    Var[Y;P] = Var[m;P] + ∫ w, v w ∂P := by
  rw [← integral_condVar_add_variance_condExp g sq,variance_congr loc,
    integral_congr_ae noise,add_comm]

/-- The fresh intercept and slope use two independent unit innovations.
    Coefficient correlation equals r when the scales are positive. -/
theorem channel (x y r s t u v : ℝ) :
    x*u+t*(y*(r*u+s*v)) = (x+t*y*r)*u+t*y*s*v := by ring

theorem between (x y r s t : ℝ) (h : r^2+s^2=1) :
    (x+t*y*r)^2+(t*y*s)^2=x^2+2*t*x*y*r+t^2*y^2 := by
  linear_combination t^2*y^2*h

/-- Rescaling coordinates of the conditional Gaussian by fixed positive
    scales acts on rows of the Cholesky factor. Use the same innovations. -/
theorem rescale (a b x y z μ ν c d u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (c+a*((μ-c)/a+x/a*u), d+b*((ν-d)/b+y/b*u+z/b*v)) =
      (μ+x*u,ν+y*u+z*v) := by
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

/-- In a Gaussian update, a later noisy observation changes an earlier
    latent prediction whenever their posterior covariance is nonzero. -/
theorem update (v w c noise : ℝ) (hw : 0 ≤ w) (hn : 0 < noise) (hc : c ≠ 0) :
    v - c^2/(w+noise) < v := sub_lt_self _ (by positivity)

end
end TopicsSampling.Patient
