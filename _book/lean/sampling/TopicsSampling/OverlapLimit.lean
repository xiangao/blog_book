module
public import TopicsSampling.Ratio

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TopicsSampling.OverlapLimit
variable {S G Ω : Type*} [DecidableEq G]

noncomputable def indicator (g : S → G) (d : S → Bool) (j : G) (t : Bool) (s : S) : ℝ :=
  if g s = j ∧ d s = t then 1 else 0

noncomputable def response (g : S → G) (d : S → Bool) (y : S → ℝ) (j : G) (t : Bool) (s : S) :=
  indicator g d j t s * y s

noncomputable def size (r : G → Bool → ℝ) (j : G) := r j false + r j true
noncomputable def weight (r : G → Bool → ℝ) (j : G) := r j false * r j true / size r j
noncomputable def gap (m : G → Bool → ℝ) (j : G) := m j true - m j false

variable [Fintype G]
noncomputable def adjust (r m : G → Bool → ℝ) := ∑ j, size r j * gap m j
noncomputable def pool (r m : G → Bool → ℝ) := (∑ j, weight r j * gap m j) / ∑ j, weight r j

omit [Fintype G] [DecidableEq G] in
theorem normalize (r : G → Bool → ℝ) (j : G) (h : 0 < size r j) :
    let p := r j true / size r j
    weight r j = size r j * p * (1-p) := by
  intro p
  unfold p weight
  field_simp
  unfold size
  ring

omit [DecidableEq G] in
theorem continuous [Nonempty G] (r m : G → Bool → ℝ) (pos : ∀ j t, 0 < r j t)
    (R M : ℕ → G → Bool → ℝ)
    (cr : ∀ j t, Tendsto (fun n => R n j t) atTop (𝓝 (r j t)))
    (cm : ∀ j t, Tendsto (fun n => M n j t) atTop (𝓝 (m j t))) :
    Tendsto (fun n => adjust (R n) (M n)) atTop (𝓝 (adjust r m)) ∧
      Tendsto (fun n => pool (R n) (M n)) atTop (𝓝 (pool r m)) := by
  have hp (j : G) : 0 < size r j := add_pos (pos j false) (pos j true)
  have w : 0 < ∑ j, weight r j :=
    sum_pos (fun j _ => div_pos (mul_pos (pos j false) (pos j true)) (hp j)) univ_nonempty
  have hs (j : G) : Tendsto (fun n => size (R n) j) atTop (𝓝 (size r j)) :=
    (cr j false).add (cr j true)
  have hw (j : G) : Tendsto (fun n => weight (R n) j) atTop (𝓝 (weight r j)) :=
    ((cr j false).mul (cr j true)).div (hs j) (hp j).ne'
  have hd (j : G) : Tendsto (fun n => gap (M n) j) atTop (𝓝 (gap m j)) :=
    (cm j true).sub (cm j false)
  exact ⟨tendsto_finsetSum univ (fun j _ => (hs j).mul (hd j)),
    (tendsto_finsetSum univ (fun j _ => (hw j).mul (hd j))).div
      (tendsto_finsetSum univ fun j _ => hw j) w.ne'⟩

variable [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → S}

/-- Cell shares and outcome totals use the same iid draws. -/
theorem cellLaws (ind : iIndepFun X P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (g : S → G) (d : S → Bool) (y : S → ℝ)
    (hd : ∀ j t, Measurable (indicator g d j t)) (hy : Measurable y)
    (iy : Integrable (y ∘ X 0) P)
    (r m : G → Bool → ℝ)
    (mass : ∀ j t, ∫ ω, indicator g d j t (X 0 ω) ∂P = r j t)
    (mean : ∀ j t, ∫ ω, response g d y j t (X 0 ω) ∂P = r j t * m j t) :
    ∀ᵐ ω ∂P, ∀ j t,
      Tendsto (fun n => Ratio.avg X (indicator g d j t) n ω) atTop (𝓝 (r j t)) ∧
      Tendsto (fun n => Ratio.avg X (response g d y j t) n ω) atTop (𝓝 (r j t * m j t)) := by
  have idn (j : G) (t : Bool) : Integrable (indicator g d j t ∘ X 0) P := by
    apply (integrable_const (μ := P) (1:ℝ)).mono'
      (((hd j t).comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable)
    filter_upwards with ω
    simp only [Function.comp_apply,indicator]
    split <;> simp
  have mr (j : G) (t : Bool) : Measurable (response g d y j t) := (hd j t).mul hy
  have ir (j : G) (t : Bool) : Integrable (response g d y j t ∘ X 0) P := by
    apply iy.mono (((mr j t).comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable)
    filter_upwards with ω
    simp only [Function.comp_apply,response,indicator]
    split <;> simp
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun t => ?_
  filter_upwards [Ratio.average ind ident (hd j t) (idn j t),
    Ratio.average ind ident (mr j t) (ir j t)] with ω hr hw
  rw [mass] at hr
  rw [mean] at hw
  exact ⟨hr, hw⟩

/-- Empirical shares, treatment variances and both arm means are estimated
    on the same sample. With finite support and overlap all denominators
    are eventually positive almost surely. -/
theorem limits [Nonempty G] (ind : iIndepFun X P)
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (g : S → G) (d : S → Bool) (y : S → ℝ)
    (hd : ∀ j t, Measurable (indicator g d j t)) (hy : Measurable y)
    (iy : Integrable (y ∘ X 0) P)
    (r m : G → Bool → ℝ) (pos : ∀ j t, 0 < r j t)
    (mass : ∀ j t, ∫ ω, indicator g d j t (X 0 ω) ∂P = r j t)
    (mean : ∀ j t, ∫ ω, response g d y j t (X 0 ω) ∂P = r j t * m j t) :
    ∀ᵐ ω ∂P,
      let R := fun n j t => Ratio.avg X (indicator g d j t) n ω
      let M := fun n j t => Ratio.fit X (response g d y j t) (indicator g d j t) n ω
      (∀ᶠ n in atTop, ∀ j t, 0 < R n j t) ∧
      Tendsto (fun n => adjust (R n) (M n)) atTop (𝓝 (adjust r m)) ∧
      Tendsto (fun n => pool (R n) (M n)) atTop (𝓝 (pool r m)) := by
  filter_upwards [cellLaws ind ident g d y hd hy iy r m mass mean] with ω h
  have ha (j t) := (h j t).1
  have hb (j t) := (h j t).2.div (ha j t) (pos j t).ne'
  simp only [fun j t => mul_div_cancel_left₀ (m j t) (pos j t).ne'] at hb
  intro R M
  exact ⟨Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun t =>
    (ha j t).eventually_const_lt (pos j t), continuous r m pos R M ha hb⟩

end TopicsSampling.OverlapLimit
