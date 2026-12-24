module
public import TopicsSampling.CellLimit
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.Ratio

variable {Ω S G : Type*} {X : ℕ → Ω → S}

/-- Second moment of the estimated influence for a single cell.
    The factor n/(n-k) is introduced once for the whole contrast. -/
noncomputable def plug (X : ℕ → Ω → S) (u d : S → ℝ) (n : ℕ) (ω : Ω) :=
  avg X (fun s => influence u d (avg X d n ω) (fit X u d n ω) s ^ 2) n ω

/-- Here u is the cell outcome (zero elsewhere) and d the indicator.
    The correction for estimating m vanishes for large n. -/
theorem decompose (X : ℕ → Ω → S) (u d : S → ℝ)
    (bin : ∀ s, d s = 0 ∨ d s = 1) (off : ∀ s, d s = 0 → u s = 0)
    (p m : ℝ) (hp : 0 < p) (n : ℕ) (ω : Ω) :
    plug X u d n ω =
      (p^2 * avg X (fun s => influence u d p m s ^ 2) n ω +
        2 * (m - fit X u d n ω) * avg X u n ω +
        ((fit X u d n ω)^2 - m^2) * avg X d n ω) / (avg X d n ω)^2 := by
  let a := fit X u d n ω
  let b := avg X d n ω
  have eq (s : S) : influence u d b a s ^ 2 =
      (p^2 * influence u d p m s ^ 2 + 2*(m-a)*u s + (a^2-m^2)*d s) / b^2 := by
    unfold influence
    rw [div_pow,div_pow, mul_div_cancel₀ _ (by positivity : p^2 ≠ 0)]
    rcases bin s with h|h
    · rw [off s h,h]; ring
    · rw [h]; ring
  change avg X (fun s => influence u d b a s ^ 2) n ω = _
  simp_rw [eq]
  change _ = (p^2 * avg X (fun s => influence u d p m s ^ 2) n ω +
    2*(m-a)*avg X u n ω + (a^2-m^2)*avg X d n ω) / b^2
  unfold avg
  rw [← sum_div,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  ring

theorem residuals (X : ℕ → Ω → S) (u d : S → ℝ) (n : ℕ) (ω : Ω) :
    plug X u d n ω = (n:ℝ) *
      (∑ i ∈ range n, (u (X i ω) - fit X u d n ω * d (X i ω))^2) /
      (∑ i ∈ range n, d (X i ω))^2 := by
  unfold plug avg influence
  simp_rw [div_pow]
  rw [← sum_div,div_div_eq_mul_div]
  by_cases hn : (n:ℝ) = 0
  · simp [hn]
  field_simp

variable [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}

theorem plugMeas (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {u d : S → ℝ} (hu : Measurable u) (hd : Measurable d) (n : ℕ) :
    AEMeasurable (plug X u d n) P := by
  have a := avgMeas ident hu n
  have b := avgMeas ident hd n
  exact (Finset.aemeasurable_fun_sum (range n) fun i _ =>
    ((((ident i).comp hu).aemeasurable_fst.sub
      ((a.div b).mul ((ident i).comp hd).aemeasurable_fst)).div b).pow_const 2).div
      aemeasurable_const

theorem plugLimit (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {u d : S → ℝ} (hu : Measurable u) (hd : Measurable d)
    (iu : Integrable (u ∘ X 0) P) (idn : Integrable (d ∘ X 0) P)
    (bin : ∀ s, d s = 0 ∨ d s = 1) (off : ∀ s, d s = 0 → u s = 0)
    {p m : ℝ} (hp : 0 < p) (mass : ∫ ω, d (X 0 ω) ∂P = p)
    (target : ∫ ω, u (X 0 ω) ∂P = p*m) (mom : MemLp (influence u d p m ∘ X 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => plug X u d n ω) atTop
      (𝓝 (∫ ω, influence u d p m (X 0 ω) ^ 2 ∂P)) := by
  have hsq : Measurable (fun s => influence u d p m s ^ 2) := by
    unfold influence
    fun_prop
  filter_upwards [average ind ident hu iu,average ind ident hd idn,
    average ind ident hsq mom.integrable_sq,consistent ind ident hu hd iu idn hp mass target]
    with ω ha hb hq hf
  rw [mass] at hb
  have t := (((hq.const_mul (p^2)).add
    (((tendsto_const_nhds (x := m)).sub hf.2).const_mul 2 |>.mul ha)).add
      (((hf.2.pow 2).sub (tendsto_const_nhds (x := m^2))).mul hb)).div
        (hb.pow 2) (by positivity)
  simp only [sub_self,mul_zero,zero_mul,add_zero,mul_div_cancel_left₀ _ (by positivity : p^2 ≠ 0)] at t
  simp_rw [decompose X u d bin off p m hp]
  exact t

end TopicsSampling.Ratio
