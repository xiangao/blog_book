module
public import TopicsSampling.GeneratorMargin

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real TopicsSampling.Ordinal
namespace TopicsSampling.ListTest
noncomputable section

theorem tail (μ σ c : ℝ) (h : 0 < σ) :
    normal.real {x | c < μ + σ*x} = Φ ((μ-c)/σ) := by
  rw [← Generator.chance]
  congr 1
  ext x
  simp only [mem_ofPred_eq,← neg_lt_iff_pos_add',← neg_div,div_lt_iff₀ h]
  constructor <;> intro <;> nlinarith

theorem level (μ σ z : ℝ) (h : 0 < σ) :
    normal.real {x | μ-z*σ < μ+σ*x} = Φ z := by
  rw [tail _ _ _ h,sub_sub_cancel,mul_div_cancel_right₀ _ h.ne']

theorem both (μ σ l u : ℝ) (h : 0 < σ) (order : l ≤ u) :
    normal.real {x | μ+σ*x < l ∨ u < μ+σ*x} = Φ ((l-μ)/σ)+Φ ((μ-u)/σ) := by
  have e : {x | μ+σ*x < l ∨ u < μ+σ*x} = Iio ((l-μ)/σ) ∪ {x | u < μ+σ*x} := by
    ext x
    simp only [mem_ofPred_eq,mem_union,mem_Iio,lt_div_iff₀ h]
    exact or_congr (by rw [mul_comm];constructor <;> intro <;> linarith) Iff.rfl
  have sep : Disjoint (Iio ((l-μ)/σ)) {x | u < μ+σ*x} := by
    apply disjoint_left.mpr
    intro x a b
    have d := (lt_div_iff₀ h).mp (mem_Iio.mp a)
    change u < μ+σ*x at b
    nlinarith
  have : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  rw [e,measureReal_union sep (measurableSet_lt (by fun_prop) (by fun_prop)),
    measureReal_congr Iio_ae_eq_Iic,tail μ σ u h]
  rfl

/-- v is neutral variance, r is sensitive variance plus twice the
    covariance with the neutral sum. m is the size of either arm. -/
theorem scales {m v r : ℝ} (hm : 0 < m) (_hv : 0 ≤ v) :
    √(2*v/m) = 2*√v/√(2*m) ∧
    √(r/m+2*v/m) = √(2*r+4*v)/√(2*m) := by
  constructor
  · rw [show 2*√v = √(4*v) by rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]],
       ← sqrt_div' _ (by positivity : 0 ≤ 2*m)]
    congr 1
    field_simp
    ring
  · rw [← sqrt_div' _ (by positivity : 0 ≤ 2*m)]
    congr 1
    field_simp
    ring

theorem index {m b : ℝ} (δ a z : ℝ) (hm : 0 < m) (hb : 0 < b) :
    normal.real {x | -z*(a/√(2*m)) < δ+(b/√(2*m))*x} = Φ ((δ*√(2*m)+z*a)/b) := by
  rw [tail _ _ _ (by positivity)]
  congr 1
  field_simp
  ring

theorem plan (m : ℕ) (δ a b z q : ℝ) (hm : 0 < m)
    (hd : 0 < δ) (hb : 0 < b) (h : 0 ≤ q*b-z*a) :
    Φ q ≤ normal.real {x | -z*(a/√(2*m)) < δ+(b/√(2*m))*x} ↔
      ⌈((q*b-z*a)/δ)^2 / 2⌉₊ ≤ m := by
  rw [index δ a z (by positivity) hb,Ordinal.strict.le_iff_le,Nat.ceil_le,
    le_div_iff₀ hb,← sub_le_iff_le_add,mul_comm δ,← div_le_iff₀ hd,
    ← sq_le_sq₀ (div_nonneg h hd.le) (sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  constructor <;> intro <;> linarith

end
end TopicsSampling.ListTest
