import TopicsLean.WageGap

namespace TopicsLean.WageSelection
open Finset

/-- The indicator may select workers or a particular occupation.
    r is the selection probability and y the group population mean. -/
theorem shift (r y joint : ℝ) (hr : 0 < r) :
    joint/r-y = (joint-r*y)/r := by field_simp

/-- With a wage-raising unobserved binary characteristic of prevalence p,
    s and t are the selection rates with and without that characteristic. -/
noncomputable def high (p s t : ℝ) := p*s/(p*s+(1-p)*t)

theorem higher (p s t : ℝ) (hp : 0 < p) (hu : p < 1) (hs : 0 < s) (ht : 0 < t) :
    p < high p s t ↔ t < s := by
  have h := sub_pos.mpr hu
  rw [high,lt_div_iff₀ (by positivity)]
  have z := mul_pos hp h
  constructor
  · intro h'; apply lt_of_mul_lt_mul_left _ z.le; linarith
  · intro h'; linarith [mul_lt_mul_of_pos_left h' z]

theorem signed (p a b c d : ℝ) (hp : 0 < p) (hu : p < 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    high p a b > high p c d ↔ a*d > c*b := by
  have h := sub_pos.mpr hu
  rw [gt_iff_lt,gt_iff_lt,high,high,div_lt_div_iff₀ (by positivity) (by positivity)]
  have z := mul_pos hp h
  constructor
  · intro h'; apply lt_of_mul_lt_mul_left _ z.le; linarith
  · intro h'; linarith [mul_lt_mul_of_pos_left h' z]

/-- Both groups are positively selected, with women less likely to enter
    at either U value. Either direction for the within-cell gap is possible. -/
theorem ambiguous :
    let u := high (1/2) (2/5) (1/5)
    let v := high (1/2) (9/10) (3/10)
    let w := high (1/2) (3/5) (2/5)
    1/2 < w ∧ w < u ∧ u < v := by norm_num [high]

theorem attenuation (gap bias : ℝ) (neg : gap < 0) :
    |gap+bias| < |gap| ↔ 0 < bias ∧ bias < -2*gap := by
  rw [abs_lt,abs_of_neg neg]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-- An observed 4-point change admits opposing explanations. -/
theorem indistinguishable (raw adjusted mediated : ℝ) :
    ∃ direct bias, raw = direct + mediated ∧ adjusted = direct + bias :=
  ⟨raw-mediated,adjusted-raw+mediated,by ring,by ring⟩

variable {I G M : Type*} [Fintype I] [Fintype G] [Fintype M]

/-- Within a baseline stratum, a is the indicator for the requested
    exposure and b for the requested mediator value. The two
    factorizations express sequential mean exchangeability. -/
theorem cell (p a b y f : I → ℝ) (e g : ℝ) (he : 0 < e) (hg : 0 < g)
    (obs : ∀ i, a i*b i*y i = a i*b i*f i)
    (treatment : ∑ i, p i * (a i*f i) = e * ∑ i, p i*f i)
    (mediator : ∑ i, p i * (a i*b i*f i) = g * ∑ i, p i * (a i*f i)) :
    (∑ i, p i * (a i*b i*y i))/(e*g) = ∑ i, p i*f i := by
  simp_rw [obs,mediator,treatment]
  field_simp
  ring

/-- A common standardization of controlled effects is distinct from an
    average that holds the mediator at one fixed level. -/
theorem common (p : G → ℝ) (r u v : G → M → ℝ) (m : M) (one : ∀ g, ∑ j, r g j = 1) :
    (∑ g, p g * ∑ j, r g j * (u g j-v g j)) - (∑ g, p g * (u g m-v g m)) =
    ∑ g, p g * ∑ j, r g j * ((u g j-v g j)-(u g m-v g m)) := by
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul,one,one_mul]
  simp only [mul_sub,sum_sub_distrib]

end TopicsLean.WageSelection
