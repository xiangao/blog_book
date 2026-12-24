module
public import TopicsSampling.Delta

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace TopicsSampling.SlopePath
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def along (H : E → E →L[ℝ] E) (b a : E) :=
  ∫ t in (0:ℝ)..1, H (b + t • (a-b))

/-- Use the negative derivative of the sample score. No claim that
    a single intermediate parameter works for all coordinates. -/
theorem root {s : E → E} {H : E → E →L[ℝ] E}
    (der : ∀ x, HasFDerivAt s (H x) x) (hc : Continuous H)
    {b a : E} (fit : s a = 0) :
    (-along H b a) (a-b) = s b := by
  have line (t : ℝ) : HasDerivAt (fun r : ℝ => b + r • (a-b)) (a-b) t := by
    simpa using ((hasDerivAt_id t).smul_const (a-b)).const_add b
  have path (t : ℝ) (_ : t ∈ Set.uIcc (0:ℝ) 1) :=
    (der (b + t • (a-b))).comp_hasDerivAt t (line t)
  have c : Continuous (fun t : ℝ => H (b + t • (a-b))) := hc.comp (by fun_prop)
  unfold along
  rw [_root_.neg_apply,ContinuousLinearMap.intervalIntegral_apply (c.intervalIntegrable 0 1)]
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt path
    ((c.clm_apply continuous_const).intervalIntegrable 0 1)
  simpa [Function.comp_def,add_comm b,fit] using congrArg Neg.neg ft

variable {I : Type*} [Fintype I]

noncomputable def φ := gaussianPDFReal 0 1
noncomputable def slope (X : I → E →L[ℝ] ℝ) (L : E →L[ℝ] ℝ) (a : E) :=
  (∑ i, φ (X i a) * L a) / Fintype.card I
noncomputable def grad (X : I → E →L[ℝ] ℝ) (L : E →L[ℝ] ℝ) (a : E) :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i,
    (φ (X i a) • L + (L a) • ((-X i a * φ (X i a)) • X i))

theorem normal (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp.const_mul
    (√(2*π))⁻¹
  convert! h using 1
  · ext
    simp [φ,gaussianPDFReal]
  · simp [φ,gaussianPDFReal]
    ring

omit [CompleteSpace E] in
theorem derivative (X : I → E →L[ℝ] ℝ) (L : E →L[ℝ] ℝ) (a : E) :
    HasFDerivAt (slope X L) (grad X L a) a := by
  have h (i : I) := ((normal (X i a)).comp_hasFDerivAt a (X i).hasFDerivAt).mul L.hasFDerivAt
  have g := (HasFDerivAt.fun_sum (u := univ) (fun i _ => h i)).const_smul
    (Fintype.card I : ℝ)⁻¹
  convert! g using 1
  funext z
  simp [slope,div_eq_inv_mul]

omit [CompleteSpace E] in
theorem grid (X : I → E →L[ℝ] ℝ) (L : E →L[ℝ] ℝ) (b a : E) :
    Delta.segment (fun _ => grad X L) b a 0 (a-b) = slope X L a - slope X L b := by
  have c : Continuous φ := continuous_iff_continuousAt.mpr fun x => (normal x).continuousAt
  refine Delta.difference (F := fun _ => slope X L) (fun _ => derivative X L) ?_ b a 0
  unfold Function.uncurry grad
  fun_prop

end TopicsSampling.SlopePath
