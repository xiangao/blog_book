module
public import TopicsSampling.SignalBand
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace TopicsSampling.Bartik
noncomputable section

/-- Every neighborhood of zero has positive density, even for an
    arbitrarily large first-stage mean in standard deviation units. -/
theorem inverse (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ Integrable (fun x : ℝ => x⁻¹) (gaussianReal m v) := by
  intro h
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun x => by simp [gaussianPDF])] at h
  simp only [toReal_gaussianPDF,smul_eq_mul] at h
  have p (x) := (gaussianPDFReal_pos m v x hv).ne'
  have c : Continuous (gaussianPDFReal m v) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hh := (h.integrableOn (s := Set.Icc (0:ℝ) 1)).mul_continuousOn
    (c.inv₀ p).continuousOn isCompact_Icc
  have eq : (fun x => gaussianPDFReal m v x * x⁻¹ * (gaussianPDFReal m v x)⁻¹) =
      fun x : ℝ => x⁻¹ := by
    ext x
    rw [mul_right_comm,mul_inv_cancel₀ (p _),one_mul]
  change IntegrableOn (fun x => gaussianPDFReal m v x * x⁻¹ * (gaussianPDFReal m v x)⁻¹)
    (Set.Icc (0:ℝ) 1) at hh
  rw [eq] at hh
  have h' := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hh
  simp at h'

theorem nonzero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ x ∂gaussianReal m v, x ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  simp [ae_iff]

theorem affineRatio (m a c : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hc : c ≠ 0) :
    ¬ Integrable (fun x : ℝ => (c + a*x)/x) (gaussianReal m v) := by
  intro h
  apply inverse m hv
  refine ((h.sub (integrable_const a)).div_const c).congr ?_
  filter_upwards [nonzero m hv] with x hx
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem productRatio (m z a : ℝ) {v u : ℝ≥0} (hv : v ≠ 0) (hu : u ≠ 0) :
    ¬ Integrable (fun p : ℝ × ℝ => (p.2 + a*p.1)/p.1)
      ((gaussianReal m v).prod (gaussianReal z u)) := by
  intro h
  obtain ⟨c,hc,hi⟩ := ((nonzero z hu).and h.prod_left_ae).exists
  exact affineRatio m a c hv hc hi

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F H : Ω → ℝ}

/-- Project the structural moment on the first-stage moment. The residual
    is independent of that moment and has positive variance. -/
theorem noMean (g : HasGaussianLaw (fun w => (F w,H w)) P)
    (h : 0 < Var[H;P]) (gap : Var[H;P] < Var[F;P])
    (cross : cov[F,H;P] = Var[H;P]) :
    ¬ Integrable (fun w => H w / F w) P := by
  let a := Var[H;P]/Var[F;P]
  let R := fun w => H w - a * F w
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    { toFun := fun x => (x.1,x.2 - a*x.1)
      map_add' := by intros;ext <;> simp; ring
      map_smul' := by intros;ext <;> simp; ring
      cont := by fun_prop }
  have joint : HasGaussianLaw (fun w => (F w,R w)) P := g.map L
  have vf := h.trans gap
  have z : cov[F,R;P] = 0 := by
    unfold R
    rw [covariance_fun_sub_right g.fst.memLp_two g.snd.memLp_two
      (g.fst.memLp_two.const_mul a),cross,covariance_const_mul_right,
      covariance_self g.fst.aemeasurable,div_mul_cancel₀ _ vf.ne',sub_self]
  have vr : 0 < Var[R;P] := by
    rw [← covariance_self joint.snd.aemeasurable]
    change 0 < cov[fun w => H w - a * F w,R;P]
    rw [covariance_fun_sub_left g.snd.memLp_two (g.fst.memLp_two.const_mul a)
      joint.snd.memLp_two,covariance_const_mul_left,z,mul_zero,sub_zero]
    unfold R
    rw [covariance_fun_sub_right g.snd.memLp_two g.snd.memLp_two
      (g.fst.memLp_two.const_mul a),covariance_const_mul_right,
      covariance_self g.snd.aemeasurable,covariance_comm (X := H) (Y := F),cross]
    exact sub_pos.mpr (mul_lt_of_lt_one_left h (by exact (div_lt_one vf).mpr gap))
  intro hi
  have bad : Integrable (fun p : ℝ × ℝ => (p.2 + a*p.1)/p.1)
      (P.map (fun w => (F w,R w))) := by
    rw [integrable_map_measure (by apply Measurable.aestronglyMeasurable; fun_prop) joint.aemeasurable]
    simpa only [Function.comp_def,R,sub_add_cancel] using hi
  rw [IndepFun.map_prod_eq_prod_map_map g.fst.aemeasurable joint.snd.aemeasurable
    (joint.indepFun_of_covariance_eq_zero z),g.fst.map_eq_gaussianReal,
    joint.snd.map_eq_gaussianReal] at bad
  exact productRatio _ _ a (Real.toNNReal_pos.mpr vf).ne'
    (Real.toNNReal_pos.mpr vr).ne' bad

omit [IsProbabilityMeasure P] in
/-- Exact coverage of the inverted moment test, with known numerator
    variance. The strength of the first stage affects the random width. -/
theorem pivot (g : HasGaussianLaw (fun w => (F w,H w)) P)
    (m : ∫ w, H w ∂P = 0) {s : ℝ} (pos : 0 < s) (var : Var[H;P] = s^2)
    (vf : 0 < Var[F;P]) (z : ℝ) :
    P {w | |H w / F w| ≤ s*z / |F w|} = gaussianReal 0 1 (Set.Icc (-z) z) := by
  have nz : ∀ᵐ w ∂P, F w ≠ 0 := by
    rw [← ae_map_iff g.fst.aemeasurable (p := fun x => x ≠ 0)
      (measurableSet_singleton (0:ℝ)).compl,g.fst.map_eq_gaussianReal]
    exact nonzero _ (Real.toNNReal_pos.mpr vf).ne'
  rw [← Kalman.normalBand 0 s z pos,← m,← var,← g.snd.map_eq_gaussianReal,
    Measure.map_apply_of_aemeasurable g.snd.aemeasurable measurableSet_Icc,m]
  apply measure_congr
  filter_upwards [nz] with w hw
  simp only [Set.mem_preimage,Set.mem_Icc,abs_div,
    div_le_div_iff_of_pos_right (abs_pos.mpr hw),abs_le,zero_sub,zero_add]

end
end TopicsSampling.Bartik
