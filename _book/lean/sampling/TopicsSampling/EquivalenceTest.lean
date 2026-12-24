module
public import TopicsSampling.ListNormal

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real TopicsSampling.Ordinal
namespace TopicsSampling.Equivalence
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- This reference includes a fixed positive denominator and a square
    root of an independent chi-square divided by its degrees of freedom.
    Any denominator law on the positive half-line is allowed. -/
def ref (H : Ω → ℝ) (x : ℝ) := ∫ w, Φ (x * H w) ∂P

theorem bounded {H : Ω → ℝ} (m : Measurable H) (x : ℝ) :
    Integrable (fun w => Φ (x * H w)) P := by
  apply (integrable_const (1 : ℝ)).mono' ((strict.monotone.measurable.comp
    (measurable_const.mul m)).aestronglyMeasurable)
  filter_upwards with w
  change ‖Φ (x * H w)‖ ≤ 1
  rw [Real.norm_of_nonneg (Ordinal.range _).1.le]
  exact (Ordinal.range _).2.le

theorem increasing {H : Ω → ℝ} (m : Measurable H) (p : ∀ᵐ w ∂P, 0 < H w) :
    StrictMono (ref P H) := by
  intro x y h
  have z : ∀ᵐ w ∂P, 0 < Φ (y * H w) - Φ (x * H w) := by
    filter_upwards [p] with w hw
    exact sub_pos.mpr (strict (mul_lt_mul_of_pos_right h hw))
  have i := (bounded P m y).sub (bounded P m x)
  unfold ref
  apply sub_pos.mp
  rw [← integral_sub (bounded P m y) (bounded P m x)]
  apply lt_of_le_of_ne (integral_nonneg_of_ae (z.mono fun _ a => a.le))
  intro eq
  have a := (integral_eq_zero_iff_of_nonneg_ae (z.mono fun _ b => b.le) i).mp eq.symm
  obtain ⟨w,b,c⟩ := (z.and a).exists
  exact b.ne' c

theorem upper {H : Ω → ℝ} (m : Measurable H) (x : ℝ) :
    (P.prod normal).real {z | x*H z.1 < z.2} = ref P H (-x) := by
  let E := {z : Ω × ℝ | x*H z.1 < z.2}
  have h : MeasurableSet E := measurableSet_lt (by fun_prop) (by fun_prop)
  rw [← integral_indicator_one h]
  erw [integral_prod _ ((integrable_const (1:ℝ)).indicator h)]
  apply integral_congr_ae
  filter_upwards with w
  have e : (fun y => E.indicator (1 : Ω × ℝ → ℝ) (w,y)) =
      {y : ℝ | x*H w < 0+1*y}.indicator 1 := by ext y; simp [E,indicator]
  erw [e,integral_indicator_one (measurableSet_lt (by fun_prop) (by fun_prop)),
    ListTest.tail 0 1 _ one_pos]
  simp

theorem lower {H : Ω → ℝ} (m : Measurable H) (x : ℝ) :
    (P.prod normal).real {z | z.2 < x*H z.1} = ref P H x := by
  let E := {z : Ω × ℝ | z.2 < x*H z.1}
  have h : MeasurableSet E := measurableSet_lt (by fun_prop) (by fun_prop)
  rw [← integral_indicator_one h]
  erw [integral_prod _ ((integrable_const (1:ℝ)).indicator h)]
  apply integral_congr_ae
  filter_upwards with w
  have e : (fun y => E.indicator (1 : Ω × ℝ → ℝ) (w,y)) =
      (Iio (x*H w)).indicator 1 := rfl
  have : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  erw [e,integral_indicator_one measurableSet_Iio,measureReal_congr Iio_ae_eq_Iic]
  rfl

theorem critical {H : Ω → ℝ} (m : Measurable H) (p : ∀ᵐ w ∂P, 0 < H w)
    (x l u s c α : ℝ) (hs : 0 < s) (cut : ref P H (-c) = α) :
    (ref P H (-((x-l)/s)) < α ∧ ref P H ((x-u)/s) < α) ↔
      l < x-c*s ∧ x+c*s < u := by
  have h := increasing P m p
  rw [← cut,h.lt_iff_lt,h.lt_iff_lt,neg_lt_neg_iff,lt_div_iff₀ hs,div_lt_iff₀ hs]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- The matching interval has coverage 1-2α under this pivot law. -/
theorem coverage {H : Ω → ℝ} (m : Measurable H) (p : ∀ w, 0 ≤ H w)
    (c α : ℝ) (hc : 0 ≤ c) (cut : ref P H (-c) = α) :
    (P.prod normal).real {z | -c*H z.1 ≤ z.2 ∧ z.2 ≤ c*H z.1} = 1-2*α := by
  let L := {z : Ω × ℝ | z.2 < -c*H z.1}
  let U := {z : Ω × ℝ | c*H z.1 < z.2}
  have a : MeasurableSet L := measurableSet_lt (by fun_prop) (by fun_prop)
  have b : MeasurableSet U := measurableSet_lt (by fun_prop) (by fun_prop)
  have d : Disjoint L U := by
    apply disjoint_left.mpr
    intro z l u
    have h := mul_nonneg hc (p z.1)
    exact (not_lt_of_ge (by linarith : c*H z.1 ≥ -c*H z.1)) (lt_trans u l)
  rw [show {z : Ω × ℝ | -c*H z.1 ≤ z.2 ∧ z.2 ≤ c*H z.1} = (L ∪ U)ᶜ by
       ext; simp [L,U], measureReal_compl (a.union b),measureReal_union d b,
       probReal_univ,lower P m,upper P m,cut]
  ring

theorem size (X W : Ω → ℝ) (θ l u α : ℝ) (null : θ ≤ l ∨ u ≤ θ)
    (lo : P.real {w | X w < θ-W w} ≤ α) (hi : P.real {w | θ+W w < X w} ≤ α) :
    P.real {w | l < X w-W w ∧ X w+W w < u} ≤ α := by
  rcases null with a|a
  · refine le_trans (measureReal_mono ?_) hi
    intro w h
    exact lt_of_le_of_lt (add_le_add_left a _) (lt_sub_iff_add_lt.mp h.1)
  · refine le_trans (measureReal_mono ?_) lo
    intro w h
    exact lt_sub_iff_add_lt.mpr (lt_of_lt_of_le h.2 a)

/-- Gaussian power, including the case when there is no space for the
    interval strictly between the margins. -/
theorem power (μ s d c : ℝ) (hs : 0 < s) :
    normal.real {z | |μ+s*z|+c*s < d} =
      max 0 (Φ ((d-c*s-μ)/s)-Φ ((-(d-c*s)-μ)/s)) := by
  let a := (-(d-c*s)-μ)/s
  let b := (d-c*s-μ)/s
  have e : {z | |μ+s*z|+c*s < d} = Iio b \ Iic a := by
    ext z
    simp only [mem_ofPred_eq,← lt_sub_iff_add_lt,abs_lt,mem_sdiff,mem_Iio,mem_Iic,
      not_le,a,b,lt_div_iff₀ hs,div_lt_iff₀ hs]
    constructor <;> rintro ⟨l,r⟩ <;> constructor <;> nlinarith
  rw [e]
  change _ = max 0 (Φ b - Φ a)
  rcases lt_or_ge a b with h|h
  · have : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
    rw [max_eq_right (sub_nonneg.mpr (strict h).le),
      measureReal_sdiff (Iic_subset_Iio.mpr h) measurableSet_Iic,
      measureReal_congr Iio_ae_eq_Iic]
    rfl
  · rw [max_eq_left (sub_nonpos.mpr (strict.monotone h)),Set.sdiff_eq_empty.mpr
       (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr h)),measureReal_empty]

/-- A nonzero mean still permits a nonrejection with positive probability. -/
theorem inconclusive (μ s k : ℝ) (hs : 0 < s) (hk : 0 < k) :
    0 < normal.real {z | |μ+s*z| < k*s} := by
  have h := power μ s (k*s) 0 hs
  simp only [zero_mul,add_zero,sub_zero] at h
  rw [h]
  exact lt_max_of_lt_right (sub_pos.mpr (strict ((div_lt_div_iff_of_pos_right hs).mpr
    (by nlinarith))))

end
end TopicsSampling.Equivalence
