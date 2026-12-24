module
public import TopicsSampling.OrdinalLaw

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Real
namespace TopicsSampling.Ordinal
noncomputable section

/-- a = (threshold-location)/σ and c = subject SD / σ.
    The standard normal subject intercept is x. -/
def curve (a c x : ℝ) := Φ (a-c*x)

def once (a c : ℝ) := ∫ x, curve a c x ∂normal
def twice (a c : ℝ) := ∫ x, (curve a c x)^2 ∂normal

theorem first (a c : ℝ) :
    (normal.prod normal).real {z | z.2 ≤ a-c*z.1} = once a c := by
  let E := {z : ℝ × ℝ | z.2 ≤ a-c*z.1}
  have m : MeasurableSet E := measurableSet_le (by fun_prop) (by fun_prop)
  rw [← integral_indicator_one m]
  erw [integral_prod _ ((integrable_const (1:ℝ)).indicator m)]
  apply integral_congr_ae
  filter_upwards with x
  have eq : (fun y => E.indicator (1 : ℝ × ℝ → ℝ) (x,y)) =
      (Iic (a-c*x)).indicator 1 := by
    funext y
    simp only [E,indicator,mem_ofPred_eq,mem_Iic,Pi.one_apply]
  erw [eq,integral_indicator_one measurableSet_Iic]
  rfl

/-- The two errors are independent given the subject intercept.
    The joint event is the same threshold comparison on both ratings. -/
theorem pair (a c : ℝ) :
    (normal.prod (normal.prod normal)).real
      {z | z.2.1 ≤ a-c*z.1 ∧ z.2.2 ≤ a-c*z.1} = twice a c := by
  let E := {z : ℝ × ℝ × ℝ | z.2.1 ≤ a-c*z.1 ∧ z.2.2 ≤ a-c*z.1}
  have m : MeasurableSet E :=
    by
      change MeasurableSet ({z : ℝ × ℝ × ℝ | z.2.1 ≤ a-c*z.1} ∩
        {z : ℝ × ℝ × ℝ | z.2.2 ≤ a-c*z.1})
      apply MeasurableSet.inter <;> exact measurableSet_le (by fun_prop) (by fun_prop)
  rw [← integral_indicator_one m]
  erw [integral_prod _ ((integrable_const (1:ℝ)).indicator m)]
  apply integral_congr_ae
  filter_upwards with x
  let T := Iic (a-c*x)
  have eq : (fun y => E.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x,y)) =
      (T ×ˢ T).indicator 1 := by
    funext y
    simp only [E,T,indicator,mem_ofPred_eq,mem_prod,mem_Iic,Pi.one_apply]
  erw [eq,integral_indicator_one (measurableSet_Iic.prod measurableSet_Iic),
    Measure.real,Measure.prod_prod,ENNReal.toReal_mul,sq]
  rfl

theorem finite (a c : ℝ) : Integrable (curve a c) normal ∧
    Integrable (fun x => (curve a c x)^2) normal := by
  have m : Measurable (curve a c) := strict.monotone.measurable.comp
    (show Measurable (fun x => a-c*x) by fun_prop)
  constructor
  · refine (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,curve,abs_of_pos (range _).1]
    exact (range _).2.le
  · refine (integrable_const (1:ℝ)).mono' (m.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (range _).1.le (range _).2.le

theorem noPoint (t : ℝ) : ∀ᵐ x ∂normal, x ≠ t := by
  apply (gaussianReal_absolutelyContinuous 0 (one_ne_zero)).ae_le
  exact ae_iff.mpr (by simp)

/-- If c < d then the two conditional probabilities cross exactly once.
    Centering their squares at the crossing gives a strict inequality
    at every other value, irrespective of the intercepts. -/
theorem cross {c d : ℝ} (hc : 0 ≤ c) (lt : c < d) (a b : ℝ) :
    ∃ y : ℝ, ∀ᵐ x ∂normal, (curve a c x-y)^2 < (curve b d x-y)^2 := by
  let t := (b-a)/(d-c)
  have e : a-c*t = b-d*t := by
    have u : t*(d-c) = b-a := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
    linarith
  refine ⟨Φ (a-c*t),?_⟩
  filter_upwards [noPoint t] with x hx
  unfold curve
  rcases hx.lt_or_gt with u|u
  · have l := strict.monotone (show a-c*t ≤ a-c*x by nlinarith)
    have r := strict (show a-c*x < b-d*x by nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr u)])
    exact pow_lt_pow_left₀ (sub_lt_sub_right r _) (sub_nonneg.mpr l) (by decide)
  · have l := strict.monotone (show a-c*x ≤ a-c*t by nlinarith)
    have r := strict (show b-d*x < a-c*x by nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr u)])
    rw [sub_sq_comm, sub_sq_comm (Φ (b-d*x))]
    exact pow_lt_pow_left₀ (sub_lt_sub_left r _) (sub_nonneg.mpr l) (by decide)

theorem square (a c y : ℝ) :
    Integrable (fun x => (curve a c x-y)^2) normal ∧
    (∫ x, (curve a c x-y)^2 ∂normal) = twice a c - 2*y*once a c+y^2 := by
  obtain ⟨i,j⟩ := finite a c
  have k := j.sub (i.const_mul (2*y))
  simp_rw [show ∀ z : ℝ, (z-y)^2 = z^2-2*y*z+y^2 by intro z; ring]
  refine ⟨k.add (integrable_const _),?_⟩
  erw [integral_add k (integrable_const _),integral_sub j (i.const_mul _),integral_const_mul]
  simp [once,twice]

theorem bigger {a b c d : ℝ} (hc : 0 ≤ c) (lt : c < d) (e : once a c = once b d) :
    twice a c < twice b d := by
  obtain ⟨y,h⟩ := cross hc lt a b
  obtain ⟨i,ii⟩ := square a c y
  obtain ⟨j,jj⟩ := square b d y
  have p : 0 ≤ᵐ[normal] (fun x => (curve b d x-y)^2-(curve a c x-y)^2) :=
    h.mono fun _ v => (sub_pos.mpr v).le
  have s := integral_nonneg_of_ae p
  have f := integral_eq_zero_iff_of_nonneg_ae p (j.sub i)
  have ne : ¬(fun x => (curve b d x-y)^2-(curve a c x-y)^2) =ᵐ[normal] 0 := by
    intro he
    obtain ⟨x,hx,v⟩ := (h.and he).exists
    exact (sub_pos.mpr hx).ne' v
  have q := lt_of_le_of_ne s (Ne.symm (mt f.mp ne))
  rw [integral_sub j i,jj,ii,e] at q
  linarith

theorem identify {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (m : once a c = once b d) (p : twice a c = twice b d) : c = d := by
  rcases lt_trichotomy c d with h|h|h
  · exact ((bigger hc h m).ne p).elim
  · exact h
  · exact ((bigger hd h m.symm).ne p.symm).elim

/-- With a common nonzero intercept SD in each candidate model, the
    ratio of latent residual SDs is identified even with different cuts. -/
theorem shared {a b u v s t p q r w : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hw : 0 < w)
    (m : once a (r/s) = once u (w/p)) (n : once b (r/t) = once v (w/q))
    (j : twice a (r/s) = twice u (w/p)) (k : twice b (r/t) = twice v (w/q)) :
    t/s = q/p := by
  have l := identify (by positivity) (by positivity) m j
  have g := identify (by positivity) (by positivity) n k
  rw [show t/s = r/s/(r/t) by field_simp,l,g]
  field_simp

theorem absent (a : ℝ) : once a 0 = Φ a ∧ twice a 0 = Φ a^2 := by
  simp [once,twice,curve]

theorem event {K : ℕ} {θ : Fin K → ℝ} (ord : StrictMono θ) (k : Fin K)
    (m r x y : ℝ) {s : ℝ} (hs : 0 < s) :
    rating θ (m+r*x+s*y) ≤ 1+k.val ↔ y ≤ (θ k-m)/s-r/s*x := by
  rw [threshold ord,div_mul_eq_mul_div,← sub_div,le_div_iff₀ hs]
  constructor <;> intro h <;> linarith

theorem observations {K : ℕ} {θ : Fin K → ℝ} (ord : StrictMono θ) (k : Fin K)
    (m r : ℝ) {s : ℝ} (hs : 0 < s) :
    let Y := fun x y => rating θ (m+r*x+s*y)
    (normal.prod normal).real {z | Y z.1 z.2 ≤ 1+k.val} = once ((θ k-m)/s) (r/s) ∧
    (normal.prod (normal.prod normal)).real
      {z | Y z.1 z.2.1 ≤ 1+k.val ∧ Y z.1 z.2.2 ≤ 1+k.val} = twice ((θ k-m)/s) (r/s) := by
  simp only [event ord k m r _ _ hs,first,pair,and_self]

/-- Independent rescaling is possible if either r = 0 or its value
    can vary across groups. It preserves the ratings for every realization. -/
theorem free {K : ℕ} (θ : Fin K → ℝ) (m r s x y b : ℝ) {a : ℝ} (ha : 0 < a) :
    rating (fun k => a*θ k+b) (a*m+b+a*r*x+a*s*y) = rating θ (m+r*x+s*y) := by
  rw [show a*m+b+a*r*x+a*s*y = a*(m+r*x+s*y)+b by ring]
  simp [rating,ha]

theorem ratio (d e : ℝ) :
    (1 / exp e)/(1 / exp d) = exp (d-e) ∧ (1 / exp e < 1 / exp d ↔ d < e) := by
  rw [exp_sub,div_lt_div_iff₀ (exp_pos e) (exp_pos d),one_mul,one_mul,exp_lt_exp]
  exact ⟨by field_simp,Iff.rfl⟩

end
end TopicsSampling.Ordinal
