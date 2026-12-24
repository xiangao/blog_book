import Mathlib

namespace TopicsLean.Tilt
open MeasureTheory

/-- Chapter 36, equations 1–3. Work within a baseline stratum. The
    denominator must exist, even for a fixed finite tilt parameter. -/
noncomputable def ratio (μ : Measure ℝ) (δ a : ℝ) :=
  Real.exp (δ*a) / ∫ x, Real.exp (δ*x) ∂μ

theorem normalizes (μ : Measure ℝ) (δ : ℝ)
    (hz : 0 < ∫ x, Real.exp (δ*x) ∂μ) : (∫ a, ratio μ δ a ∂μ) = 1 := by
  unfold ratio
  rw [integral_div, div_self hz.ne']

theorem positive (μ : Measure ℝ) (δ a : ℝ)
    (hz : 0 < ∫ x, Real.exp (δ*x) ∂μ) : 0 < ratio μ δ a :=
  div_pos (Real.exp_pos _) hz

/-- The radius of overlap need not be uniform. For a probability law on
    [0,1], the exponential tilt is finite and has a positive denominator. -/
theorem boundedDose (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) :
    0 < ∫ x, Real.exp (δ*x) ∂μ := by
  have hb (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : |δ*x| ≤ |δ| := by
    rw [abs_mul, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hx.2
  have hi : Integrable (fun x => Real.exp (δ*x)) μ := by
    refine (integrable_const (μ:=μ) (Real.exp |δ|)).mono' (show Continuous (fun x : ℝ => Real.exp (δ*x)) by fun_prop).aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb x hx))
  have low : (∫ _ : ℝ, Real.exp (-|δ|) ∂μ) ≤ ∫ x, Real.exp (δ*x) ∂μ := by
    apply integral_mono_ae (integrable_const _) hi
    filter_upwards [hs] with x hx
    exact Real.exp_le_exp.mpr (abs_le.mp (hb x hx)).1
  simp at low
  exact lt_of_lt_of_le (Real.exp_pos _) low

/-- Centering the reweighted response by its tilted mean removes its
    conditional drift. No efficiency or sampling claim is needed. -/
theorem centered (μ : Measure ℝ) (δ : ℝ) (m : ℝ → ℝ)
    (hz : 0 < ∫ x, Real.exp (δ*x) ∂μ)
    (hi : Integrable (fun x => ratio μ δ x * m x) μ) :
    let target := ∫ x, ratio μ δ x * m x ∂μ
    (∫ x, ratio μ δ x * (m x - target) ∂μ) = 0 := by
  intro target
  have hr : Integrable (ratio μ δ) μ := by
    by_contra hn
    have h := normalizes μ δ hz
    rw [integral_undef hn] at h
    exact zero_ne_one h
  simp only [mul_sub]
  rw [integral_sub hi (hr.mul_const target), integral_mul_const, normalizes μ δ hz,
      one_mul, sub_self]

end TopicsLean.Tilt
