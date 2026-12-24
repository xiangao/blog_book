module
public import TopicsSampling.HistoryLaw
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology

namespace TopicsSampling.Tilt
variable {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω}

/-- Normalized perturbation on the baseline sigma field. m is the
    tilted outcome mean, b the score moment of the weighted residual,
    s the score mean, r the tilted score mean. -/
noncomputable def change (m b s r : Ω → ℝ) (t : ℝ) (x : Ω) :=
  (1+t*s x)*(m x+t*b x/(1+t*r x))

noncomputable def diff (m b s r : Ω → ℝ) (t : ℝ) (x : Ω) :=
  m x*s x+b x*((1+t*s x)/(1+t*r x))

theorem safe (r t : ℝ) (hr : |r| ≤ 1) (ht : |t| < 1/2) :
    1/2 < 1+t*r ∧ 1+t*r < 3/2 := by
  have h : |t*r| < 1/2 := (abs_mul t r).trans_lt
    ((mul_le_of_le_one_right (abs_nonneg _) hr).trans_lt ht)
  exact ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩

theorem control (s r t : ℝ) (hs : |s| ≤ 1) (hr : |r| ≤ 1) (ht : |t| < 1/2) :
    |(1+t*s)/(1+t*r)| ≤ 3 := by
  have a := safe s t hs ht
  have b := safe r t hr ht
  rw [abs_div,abs_of_pos (by linarith : 0 < 1+t*s),abs_of_pos (by linarith : 0 < 1+t*r)]
  exact (div_le_iff₀ (by linarith : 0 < 1+t*r)).mpr (by linarith)

/-- A single integrable envelope bounds all the difference quotients.
    The conditional quantities can be unbounded in x. -/
theorem differentiate (m b s r : Ω → ℝ)
    (im : Integrable m P) (ib : Integrable b P) (iS : Integrable s P) (ir : Integrable r P)
    (hs : ∀ᵐ x ∂P, |s x| ≤ 1) (hr : ∀ᵐ x ∂P, |r x| ≤ 1) :
    HasDerivAt (fun t => ∫ x, change m b s r t x ∂P)
      (∫ x, m x*s x+b x ∂P) 0 := by
  let D := diff m b s r
  let B := fun x => |m x|+|b x| * 3
  have iB : Integrable B P := im.abs.add (ib.abs.mul_const _)
  have meas (t : ℝ) : AEStronglyMeasurable (D t) P := by
    have a := im.aemeasurable
    have c := ib.aemeasurable
    have d := iS.aemeasurable
    have e := ir.aemeasurable
    unfold D diff
    exact (show AEMeasurable _ P by fun_prop).aestronglyMeasurable
  have bound (t : ℝ) (ht : |t| < 1/2) : ∀ᵐ x ∂P, ‖D t x‖ ≤ B x := by
    filter_upwards [hs,hr] with x a c
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) a
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (control _ _ _ a c ht) (abs_nonneg _)
  have small : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), |t| < 1/2 :=
    ((continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds (by norm_num : |(0:ℝ)| < 1/2))
  have lim : Tendsto (fun t => ∫ x, D t x ∂P) (𝓝[≠] (0:ℝ)) (𝓝 (∫ x, m x*s x+b x ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall meas)
      (small.mono bound) iB
    filter_upwards with x
    have c : ContinuousAt (fun t => D t x) 0 := by
      unfold D diff
      fun_prop (disch:=norm_num)
    simpa [D,diff] using c.continuousWithinAt (s:={(0:ℝ)}ᶜ) |>.tendsto
  rw [hasDerivAt_iff_tendsto_slope]
  apply lim.congr'
  filter_upwards [small,self_mem_nhdsWithin] with t ht hn
  have nz : t ≠ 0 := hn
  have it := iB.mono' (meas t) (bound t ht)
  have e : change m b s r t =ᵐ[P] fun x => m x + t*D t x := by
    filter_upwards [hr] with x h
    have hp : 0 < 1+t*r x := by linarith [(safe _ _ h ht).1]
    unfold change D diff
    field_simp
    ring
  have z : change m b s r 0 = m := by funext x; simp [change]
  rw [slope_def_field,integral_congr_ae e,integral_add im (it.const_mul t),
    integral_const_mul,z]
  field_simp
  ring

end TopicsSampling.Tilt
