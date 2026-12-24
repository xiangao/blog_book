module

public import TopicsSampling.ScoreBase
public import Mathlib.Probability.StrongLaw

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TopicsSampling.Ratio
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {X : ℕ → Ω → S}

noncomputable def avg (X : ℕ → Ω → S) (f : S → ℝ) (n : ℕ) (ω : Ω) :=
  (∑ i ∈ range n, f (X i ω)) / n

noncomputable def fit (X : ℕ → Ω → S) (u d : S → ℝ) (n : ℕ) (ω : Ω) :=
  avg X u n ω / avg X d n ω

noncomputable def influence (u d : S → ℝ) (p m : ℝ) (s : S) :=
  (u s - m * d s) / p

theorem avgMeas (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {f : S → ℝ} (hf : Measurable f) (n : ℕ) :
    AEMeasurable (avg X f n) P := by
  exact (Finset.aemeasurable_fun_sum (range n)
    (fun i _ => ((ident i).comp hf).aemeasurable_fst)).div aemeasurable_const

/-- Strong law for a measurable transformation of each iid observation. -/
theorem average (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {f : S → ℝ} (hf : Measurable f) (hi : Integrable (f ∘ X 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => avg X f n ω) atTop (𝓝 (∫ ω, f (X 0 ω) ∂P)) :=
  strong_law_ae_real (fun i => f ∘ X i) hi
    (fun _ _ h => (ind.comp (fun _ => f) (fun _ => hf)).indepFun h)
    (fun i => (ident i).comp hf)

/-- Chapter 1. With u equal to the outcome times the cell indicator d,
    this is consistency of the sample cell mean. An empty sample cell
    has a totalized zero value and occurs only finitely often a.s. -/
theorem consistent (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {u d : S → ℝ} (hu : Measurable u) (hd : Measurable d)
    (iu : Integrable (u ∘ X 0) P) (idn : Integrable (d ∘ X 0) P)
    {p m : ℝ} (hp : 0 < p) (mass : ∫ ω, d (X 0 ω) ∂P = p)
    (target : ∫ ω, u (X 0 ω) ∂P = p*m) :
    ∀ᵐ ω ∂P, (∀ᶠ n in atTop, 0 < avg X d n ω) ∧
      Tendsto (fun n => fit X u d n ω) atTop (𝓝 m) := by
  filter_upwards [average ind ident hu iu,average ind ident hd idn] with ω h₁ h₂
  rw [mass] at h₂
  rw [target] at h₁
  exact ⟨h₂.eventually_const_lt hp,by
    have r := h₁.div h₂ hp.ne'
    rw [mul_div_cancel_left₀ _ hp.ne'] at r
    exact r⟩

omit [MeasurableSpace S] in
theorem centered {u d : S → ℝ} (iu : Integrable (u ∘ X 0) P)
    (idn : Integrable (d ∘ X 0) P) {p m : ℝ}
    (mass : ∫ ω, d (X 0 ω) ∂P = p)
    (target : ∫ ω, u (X 0 ω) ∂P = p*m) :
    ∫ ω, influence u d p m (X 0 ω) ∂P = 0 := by
  simp only [Function.comp_def] at iu idn
  unfold influence
  rw [integral_div,integral_sub iu (idn.const_mul m),integral_const_mul,mass,target]
  ring

omit [MeasurableSpace Ω] [MeasurableSpace S] in
/-- Exact linearization with a multiplicative random factor. -/
theorem linearization (X : ℕ → Ω → S) (u d : S → ℝ) (p m : ℝ)
    (n : ℕ) (ω : Ω) (hp : p ≠ 0) (hn : 0 < n) (hd : avg X d n ω ≠ 0) :
    Real.sqrt n * (fit X u d n ω - m) =
    ((Real.sqrt n)⁻¹ * ∑ i ∈ range n, influence u d p m (X i ω)) *
      (p / avg X d n ω) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he : Real.sqrt n = (Real.sqrt n)⁻¹ * n := by
    calc
      _ = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n) := by
        rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
      _ = _ := by rw [Real.mul_self_sqrt hn'.le]
  unfold avg at hd
  have hs := (div_ne_zero_iff.mp hd).1
  unfold fit avg influence
  rw [← Finset.sum_div,sum_sub_distrib,← mul_sum]
  conv_lhs => lhs; rw [he]
  field_simp

variable [IsProbabilityMeasure P]

/-- Replacing a statistic on exceptional samples that a.s. eventually
    disappear has no effect on its weak limit. -/
theorem transfer {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A B : ℕ → Ω → E} {Z : T → E}
    (h : TendstoInDistribution A atTop Z (fun _ => P) Q)
    (meas : ∀ n, AEMeasurable (B n) P)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, B n ω = A n ω) :
    TendstoInDistribution B atTop Z (fun _ => P) Q := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub B Z h ?_ meas
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact ((meas n).sub (h.forall_aemeasurable n)).aestronglyMeasurable
  · filter_upwards [he] with ω hω
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hω] with n hn
    exact sub_eq_zero.mpr hn

end TopicsSampling.Ratio
