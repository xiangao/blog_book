module
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace TopicsSampling.Tilt

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → ℝ} {d : ℝ}

/-- The tilt is a probability law with exactly the same null sets.
    An exponential moment, rather than a density, is required. -/
theorem support (h : Integrable (fun x => exp (d*A x)) P) :
    IsProbabilityMeasure (P.tilted (fun x => d*A x)) ∧
    P.tilted (fun x => d*A x) ≪ P ∧ P ≪ P.tilted (fun x => d*A x) :=
  ⟨isProbabilityMeasure_tilted h, tilted_absolutelyContinuous _ _, absolutelyContinuous_tilted h⟩

omit [IsProbabilityMeasure P] in
/-- This holds even with atoms and for unbounded doses inside
    the open domain of the moment generating function. -/
theorem meanSlope (h : d ∈ interior (integrableExpSet A P)) :
    HasDerivAt (fun t => ∫ x, A x ∂P.tilted (fun x => t*A x))
      (Var[A; P.tilted (fun x => d*A x)]) d := by
  rw [variance_tilted_mul h,show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  apply (analyticAt_cgf h).deriv.differentiableAt.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds h] with t ht
  exact integral_tilted_mul_self ht

theorem logSlope (h : d ∈ interior (integrableExpSet A P)) (a : ℝ) :
    HasDerivAt (fun t => log (exp (t*a)/mgf A P t))
      (a - ∫ x, A x ∂P.tilted (fun x => d*A x)) d := by
  rw [integral_tilted_mul_self h]
  have da : HasDerivAt (fun t : ℝ => t*a) a d := by simpa using (hasDerivAt_id' d).mul_const a
  apply (da.sub
    (analyticAt_cgf h).differentiableAt.hasDerivAt).congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds h] with t ht
  have pos : 0 < mgf A P t := mgf_pos (interior_subset ht)
  simp [log_div (exp_pos _).ne' pos.ne',cgf]

omit [IsProbabilityMeasure P] in
/-- A second tilt adds its parameter to the original one. Here we
    compute the new mgf, including at parameter zero. -/
theorem mgfRatio (P : Measure Ω) (A : Ω → ℝ) (d t : ℝ) :
    mgf A (P.tilted (fun x => d*A x)) t = mgf A P (d+t)/mgf A P d := by
  change (∫ x, exp (t*A x) ∂P.tilted (fun x => d*A x)) = _
  rw [integral_tilted_mul_eq_mgf]
  unfold mgf
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,add_mul,exp_add]
  ring

/-- Equality of the full laws for the Gaussian shift. This includes
    the zero-variance case. -/
theorem gaussian (m d : ℝ) (v : NNReal) :
    (gaussianReal m v).tilted (fun x => d*x) =
      (gaussianReal m v).map (fun x => x+d*v) := by
  rw [gaussianReal_map_add_const]
  have pos : d ∈ integrableExpSet id (gaussianReal m v) := by
    rw [integrableExpSet_id_gaussianReal]; exact mem_univ _
  have : IsProbabilityMeasure ((gaussianReal m v).tilted (fun x => d*x)) :=
    isProbabilityMeasure_tilted pos
  have mg : mgf id (gaussianReal (m+d*v) v) =
      mgf id ((gaussianReal m v).tilted (fun x => d*x)) := by
    funext t
    erw [mgfRatio (gaussianReal m v) id d t,mgf_id_gaussianReal,mgf_id_gaussianReal,← exp_sub]
    exact congrArg Real.exp (by ring)
  symm
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact eqOn_complexMGF_of_mgf mg (show z.re ∈ interior (integrableExpSet id
    (gaussianReal (m+d*v) v)) by simp [integrableExpSet_id_gaussianReal])

end TopicsSampling.Tilt
