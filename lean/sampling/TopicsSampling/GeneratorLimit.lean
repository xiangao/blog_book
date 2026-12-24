module
public import TopicsSampling.Ratio
public import Mathlib.Probability.CDF

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace TopicsSampling.Generator
noncomputable section

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
  {f : S → ℝ}

def law (P : Measure Ω) (X : ℕ → Ω → S) (f : S → ℝ) := P.map (f ∘ X 0)

omit [IsProbabilityMeasure P] in
/-- Conditional on fitted weights and a fixed input, use iid network
    noise and no trimming. The target is the generated distribution. -/
theorem prediction (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    (m : Measurable f) (i : Integrable (f ∘ X 0) P) :
    ∀ᵐ w ∂P, Tendsto (fun n => Ratio.avg X f n w) atTop (𝓝 (∫ y, y ∂law P X f)) := by
  rw [law,integral_map i.aemeasurable (by fun_prop)]
  exact Ratio.average ind same m i

def below (f : S → ℝ) (t : ℝ) (x : S) := (Iic t).indicator (1 : ℝ → ℝ) (f x)

theorem frequency (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    (m : Measurable f) (t : ℝ) :
    ∀ᵐ w ∂P, Tendsto (fun n => Ratio.avg X (below f t) n w) atTop
      (𝓝 (cdf (law P X f) t)) := by
  have a : Measurable ((Iic t).indicator (1 : ℝ → ℝ)) :=
    (measurable_one.indicator measurableSet_Iic)
  have b := ((same 0).comp m).aemeasurable_fst
  have u : IsProbabilityMeasure (law P X f) := by
    constructor
    rw [law,Measure.map_apply_of_aemeasurable b MeasurableSet.univ]
    simp
  have i : Integrable ((Iic t).indicator (1 : ℝ → ℝ)) (law P X f) :=
    (integrable_const 1).indicator measurableSet_Iic
  have g : Integrable (below f t ∘ X 0) P :=
    (integrable_map_measure a.aestronglyMeasurable b).mp i
  rw [cdf_eq_real,← integral_indicator_one measurableSet_Iic,law,
      integral_map b a.aestronglyMeasurable]
  exact Ratio.average ind same (a.comp m) g

/-- Rank interpolation is allowed. The empirical CDF below and above
    a reported quantile must bracket the requested probability up to
    a vanishing tolerance. Strict population crossing gives consistency. -/
theorem quantile (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    (m : Measurable f) (p q : ℝ) (est : ℕ → Ω → ℝ) (δ : ℕ → ℝ)
    (vanish : Tendsto δ atTop (𝓝 0))
    (cross : ∀ e : ℝ, 0 < e →
      cdf (law P X f) (q-e) < p ∧ p < cdf (law P X f) (q+e))
    (rank : ∀ n : ℕ, 0 < n → ∀ w x,
      (x < est n w → Ratio.avg X (below f x) n w ≤ p+δ n) ∧
      (est n w ≤ x → p-δ n ≤ Ratio.avg X (below f x) n w)) :
    ∀ᵐ w ∂P, Tendsto (fun n => est n w) atTop (𝓝 q) := by
  let e := fun k : ℕ => 1/((k:ℝ)+1)
  filter_upwards [ae_all_iff.mpr (fun k => frequency ind same m (q-e k)),
    ae_all_iff.mpr (fun k => frequency ind same m (q+e k))] with w lo hi
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  change e k < ε at hk
  obtain ⟨l,h⟩ := cross (e k) (by unfold e; positivity)
  have low := ((lo k).add vanish).eventually_lt_const (show _+0 < p by simpa using l)
  have high := ((hi k).sub vanish).eventually_const_lt (show p < _-0 by simpa using h)
  filter_upwards [low,high,eventually_gt_atTop 0] with n hn gn pos
  have left : q-e k < est n w := by
    by_contra! j
    linarith [(rank n pos w (q-e k)).2 j]
  have right : est n w ≤ q+e k := by
    by_contra! j
    linarith [(rank n pos w (q+e k)).1 j]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end TopicsSampling.Generator
