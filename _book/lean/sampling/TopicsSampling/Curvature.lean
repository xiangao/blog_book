module
public import TopicsSampling.LogitBase

@[expose] public section
open MeasureTheory RealInnerProductSpace
open scoped Topology

namespace TopicsSampling.Logit

theorem probRange (x : ℝ) : 0 < prob x ∧ prob x < 1 := by
  unfold prob
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-x)])⟩

theorem densityLip (x y : ℝ) : ‖density x - density y‖ ≤ ‖x-y‖ := by
  have c : ∀ z, ‖curve z‖ ≤ 1 := by
    intro z
    obtain ⟨p,q⟩ := probRange z
    unfold curve density
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos p,abs_of_pos (sub_pos.mpr q)]
    have h : |1 - 2 * prob z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have d : prob z * (1 - prob z) ≤ 1 :=
      (mul_le_of_le_one_right p.le (by linarith)).trans q.le
    exact (mul_le_of_le_one_left (abs_nonneg _) d).trans h
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (densityDerivative z).hasDerivWithinAt) (fun z _ => c z)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ y) (Set.mem_univ x)

/-- The secant weight is defined also when the two indices coincide. -/
noncomputable def weight (u v : ℝ) :=
  ∫ t in (0:ℝ)..1, density (u + t*(v-u))

theorem densityContinuous : Continuous density :=
  continuous_iff_continuousAt.mpr fun x => (densityDerivative x).continuousAt

theorem weightContinuous : Continuous weight.uncurry := by
  change Continuous (fun p : ℝ × ℝ => ∫ t in (0:ℝ)..1, density (p.1 + t * (p.2 - p.1)))
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hc := densityContinuous
  unfold Function.uncurry
  fun_prop

theorem weightSelf (u : ℝ) : weight u u = density u := by simp [weight]

theorem weightEq (u v : ℝ) : weight u v * (v-u) = prob v - prob u := by
  have line (t : ℝ) : HasDerivAt (fun s => u+s*(v-u)) (v-u) t := by
    simpa using ((hasDerivAt_id' t).mul_const (v-u)).const_add u
  have path (t : ℝ) (_ : t ∈ Set.uIcc (0:ℝ) 1) :=
    (probabilityDerivative _).comp t (line t)
  have c : Continuous (fun t : ℝ => density (u+t*(v-u))*(v-u)) := by
    have hc := densityContinuous
    fun_prop
  unfold weight
  rw [← intervalIntegral.integral_mul_const]
  simpa [Function.comp_def,add_comm u] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt path (c.intervalIntegrable 0 1)

theorem weightBound (z u v : ℝ) :
    ‖weight u v - density z‖ ≤ ‖u-z‖ + ‖v-z‖ := by
  have hc := densityContinuous
  have c : Continuous (fun t : ℝ => density (u + t*(v-u))) := by fun_prop
  have eq : weight u v - density z =
      ∫ t in (0:ℝ)..1, density (u+t*(v-u)) - density z := by
    rw [intervalIntegral.integral_sub (c.intervalIntegrable 0 1) intervalIntegrable_const]
    simp [weight]
  rw [eq]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖u-z‖ + ‖v-z‖) ?_) (by simp)
  intro t ht
  have h : 0 ≤ t ∧ t ≤ 1 := by simpa using Set.uIoc_subset_uIcc ht
  apply (densityLip _ _).trans
  rw [show u+t*(v-u)-z = (1-t)*(u-z)+t*(v-z) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs t,abs_of_nonneg h.1,
    abs_of_nonneg (sub_nonneg.mpr h.2)]
  exact add_le_add (mul_le_of_le_one_left (by positivity) (by linarith [h.1]))
    (mul_le_of_le_one_left (by positivity) h.2)

end TopicsSampling.Logit
