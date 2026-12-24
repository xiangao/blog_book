import TopicsLean.Logit

namespace TopicsLean.LogOdds
open Interactions Logit Real

/-- Chapter 2. The inverse logit always lies strictly inside the
    probability interval. Thus both odds and log odds are defined. -/
theorem interior (z : ℝ) : 0 < prob z ∧ prob z < 1 := by
  unfold prob
  constructor
  · positivity
  · exact inv_lt_one_of_one_lt₀ (by linarith [exp_pos (-z)])

theorem positive (z : ℝ) : 0 < density z :=
  mul_pos (interior z).1 (sub_pos.mpr (interior z).2)

theorem increasing : StrictMono prob := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(probabilityDerivative z).deriv]
  exact positive z

theorem odds (z : ℝ) : prob z / (1-prob z) = exp z := by
  rw [div_eq_iff (sub_pos.mpr (interior z).2).ne']
  unfold prob
  rw [exp_neg]
  have h := exp_pos z
  field_simp

theorem logOdds (z : ℝ) : log (prob z / (1-prob z)) = z := by
  rw [odds,log_exp]

theorem link (a b c d x y : ℝ) :
    HasDerivAt (fun s => deriv (fun t =>
      log (prob (index a b c d t s) / (1-prob (index a b c d t s)))) x) d y := by
  simp_rw [logOdds]
  exact linearInteraction a b c d x y

theorem oddsRatio (a b c d x y h k : ℝ) :
    let o := fun u v => prob (index a b c d u v) / (1-prob (index a b c d u v))
    (o (x+h) (y+k) / o x (y+k)) / (o (x+h) y / o x y) = exp (d*h*k) := by
  dsimp
  simp only [odds,← exp_sub]
  congr 1
  unfold index
  ring

noncomputable def mixed (a b c d x y : ℝ) :=
  d * density (index a b c d x y) + (b+d*y)*(c+d*x)*curve (index a b c d x y)

theorem sign (a b c d x y : ℝ) :
    0 < mixed a b c d x y ↔
    0 < d + (b+d*y)*(c+d*x)*(1-2*prob (index a b c d x y)) := by
  have e : mixed a b c d x y = density (index a b c d x y) *
      (d + (b+d*y)*(c+d*x)*(1-2*prob (index a b c d x y))) := by
    unfold mixed curve
    ring
  rw [e,mul_pos_iff_of_pos_left (positive _)]

theorem zeroProduct (a b c x y : ℝ) :
    mixed a b c 0 x y = 0 ↔ b = 0 ∨ c = 0 ∨ index a b c 0 x y = 0 := by
  have h (z : ℝ) : 1 - 2*prob z = 0 ↔ z = 0 := by
    have m : prob 0 = 1/2 := by norm_num [prob]
    constructor
    · intro hz
      apply increasing.injective
      linarith
    · rintro rfl
      linarith
  simp only [mixed,curve,zero_mul,add_zero,zero_add,mul_eq_zero,h,
    (positive _).ne',false_or,or_assoc]

theorem signReversal :
    mixed (log 3) 2 2 1 0 0 = -3/16 ∧ mixed (log 3) 2 2 1 0 (-(1/2)) > 0 := by
  have h : prob (log 3) = 3/4 := by
    norm_num [prob,exp_neg,exp_log (by norm_num : (0:ℝ)<3)]
  constructor
  · norm_num [mixed,curve,density,index,h]
  · rw [gt_iff_lt,sign]
    have hi : index (log 3) 2 2 1 0 (-(1/2)) < log 2 := by
      have l : log (3/2) ≤ (3:ℝ)/2-1 := log_le_sub_one_of_pos (by norm_num)
      rw [log_div (by norm_num) (by norm_num)] at l
      unfold index
      linarith
    have hp := increasing hi
    have ht : prob (log 2) = 2/3 := by
      norm_num [prob,exp_neg,exp_log (by norm_num : (0:ℝ)<2)]
    linarith

noncomputable def responseSlope (a b c d x y : ℝ) :=
  deriv (fun t => prob (index a b c d t y)) x

theorem finiteChange (a b c d x l u : ℝ) :
    (∫ y in l..u, mixed a b c d x y) =
      responseSlope a b c d x u - responseSlope a b c d x l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · exact fun y _ => logitMixed a b c d x y
  · have h : Continuous prob := continuous_iff_continuousAt.mpr
      fun z => (probabilityDerivative z).continuousAt
    have h₁ : Continuous density := continuous_iff_continuousAt.mpr
      fun z => (densityDerivative z).continuousAt
    have h₂ : Continuous curve := continuous_iff_continuousAt.mpr
      fun z => (curveDerivative z).continuousAt
    apply Continuous.intervalIntegrable
    unfold mixed index
    fun_prop

theorem intermediate (a b c d x l u : ℝ) (h : l < u) :
    ∃ y ∈ Set.Ioo l u, mixed a b c d x y =
      (responseSlope a b c d x u - responseSlope a b c d x l) / (u-l) := by
  refine exists_hasDerivAt_eq_slope _ _ h ?_ (fun y _ => logitMixed a b c d x y)
  exact fun y _ => (logitMixed a b c d x y).continuousAt.continuousWithinAt

end TopicsLean.LogOdds
