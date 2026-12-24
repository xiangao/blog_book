module
public import TopicsSampling.StratumCausal

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

namespace TopicsSampling.TreatmentLaw
open OverlapLimit

variable {G : Type*} [Fintype G]

/-- R and W are the empirical cell counts and outcome sums divided by
    total sample size. E gives the fitted probability of the indicated arm. -/
noncomputable def weighted (R W E : (G → Bool → ℝ)) (t : Bool) :=
  (∑ j, W j t / E j t) / (∑ j, R j t / E j t)

noncomputable def prediction (R A : (G → Bool → ℝ)) (t : Bool) := ∑ j, size R j * A j t

noncomputable def residual (R W E A : (G → Bool → ℝ)) (t : Bool) :=
  ∑ j, (W j t - R j t * A j t) / E j t

noncomputable def augmented (R W E A : (G → Bool → ℝ)) (t : Bool) :=
  prediction R A t + residual R W E A t

def Correct (r m e a : (G → Bool → ℝ)) :=
  ∀ j t, e j t = r j t / size r j ∨ a j t = m j t

variable (r m e a : (G → Bool → ℝ)) (R W E A : ℕ → (G → Bool → ℝ))

theorem armLimit (pos : ∀ j t, 0 < r j t) (he : ∀ j t, 0 < e j t)
    (correct : Correct r m e a)
    (cr : ∀ j t, Tendsto (fun n => R n j t) atTop (𝓝 (r j t)))
    (cw : ∀ j t, Tendsto (fun n => W n j t) atTop (𝓝 (r j t * m j t)))
    (ce : ∀ j t, Tendsto (fun n => E n j t) atTop (𝓝 (e j t)))
    (ca : ∀ j t, Tendsto (fun n => A n j t) atTop (𝓝 (a j t))) (t : Bool) :
    Tendsto (fun n => augmented (R n) (W n) (E n) (A n) t) atTop (𝓝 (prediction r m t)) := by
  unfold augmented prediction residual
  simp_rw [← sum_add_distrib]
  refine tendsto_finsetSum univ fun j _ => ?_
  have h := (((cr j false).add (cr j true)).mul (ca j t)).add
    (((cw j t).sub ((cr j t).mul (ca j t))).div (ce j t) (he j t).ne')
  have key : size r j * a j t + (r j t * m j t - r j t * a j t) / e j t =
      size r j * m j t := by
    rcases correct j t with h₁|h₁
    · rw [h₁,div_div_eq_mul_div]
      field_simp [(pos j t).ne']
      ring
    · simp [h₁]
  rw [← key]
  exact h

theorem standardized
    (cr : ∀ j t, Tendsto (fun n => R n j t) atTop (𝓝 (r j t)))
    (ca : ∀ j t, Tendsto (fun n => A n j t) atTop (𝓝 (m j t))) :
    Tendsto (fun n => adjust (R n) (A n)) atTop (𝓝 (adjust r m)) :=
  tendsto_finsetSum univ fun j _ =>
    ((cr j false).add (cr j true)).mul ((ca j true).sub (ca j false))

/-- With correct propensity limits, the augmentation relative to raw
    Horvitz–Thompson weighting tends to zero even for wrong mean limits. -/
theorem correction (pos : ∀ j t, 0 < r j t)
    (cr : ∀ j t, Tendsto (fun n => R n j t) atTop (𝓝 (r j t)))
    (ce : ∀ j t, Tendsto (fun n => E n j t) atTop (𝓝 (r j t / size r j)))
    (ca : ∀ j t, Tendsto (fun n => A n j t) atTop (𝓝 (a j t))) (t : Bool) :
    Tendsto (fun n => augmented (R n) (W n) (E n) (A n) t - ∑ j, W n j t / E n j t)
      atTop (𝓝 0) := by
  unfold augmented prediction residual
  simp_rw [← sum_add_distrib,← sum_sub_distrib]
  rw [← sum_const_zero (s := (univ : Finset G)) (M := ℝ)]
  refine tendsto_finsetSum univ fun j _ => ?_
  have nz := (div_pos (pos j t) (add_pos (pos j false) (pos j true))).ne'
  have h := ((cr j false).add (cr j true)).sub ((cr j t).div (ce j t) nz)
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (pos j t).ne',size,sub_self] at h
  have k := h.mul (ca j t)
  rw [zero_mul] at k
  apply k.congr'
  filter_upwards with n
  simp only [Pi.div_apply,size,div_eq_mul_inv]
  ring

theorem ipwLimit (pos : ∀ j t, 0 < r j t) (one : ∑ j, size r j = 1)
    (cr : ∀ j t, Tendsto (fun n => R n j t) atTop (𝓝 (r j t)))
    (cw : ∀ j t, Tendsto (fun n => W n j t) atTop (𝓝 (r j t * m j t)))
    (ce : ∀ j t, Tendsto (fun n => E n j t) atTop (𝓝 (r j t / size r j))) (t : Bool) :
    (∀ᶠ n in atTop, 0 < ∑ j, R n j t / E n j t) ∧
    Tendsto (fun n => weighted (R n) (W n) (E n) t) atTop (𝓝 (prediction r m t)) := by
  have nz (j) := (div_pos (pos j t) (add_pos (pos j false) (pos j true))).ne'
  have den : Tendsto (fun n => ∑ j, R n j t / E n j t) atTop (𝓝 1) := by
    rw [← one]
    refine tendsto_finsetSum univ fun j _ => ?_
    have h := (cr j t).div (ce j t) (nz j)
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (pos j t).ne'] at h
    exact h
  have num : Tendsto (fun n => ∑ j, W n j t / E n j t) atTop (𝓝 (prediction r m t)) := by
    refine tendsto_finsetSum univ fun j _ => ?_
    have eq : r j t * m j t / (r j t / size r j) = size r j * m j t := by
      rw [div_div_eq_mul_div]
      field_simp [(pos j t).ne']
    rw [← eq]
    exact (cw j t).div (ce j t) (nz j)
  have h := num.div den one_ne_zero
  rw [div_one] at h
  exact ⟨den.eventually_const_lt zero_lt_one,h⟩

noncomputable def contrast (u : Bool → ℝ) := u true - u false

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [DecidableEq G] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    {g : S → G} {d : S → Bool} {y : S → ℝ} {Y : Bool → S → ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace S] in
/-- Regroup the fitted row contributions by stratum, including empty cells.
    This identity uses no independence between the fits and the data. -/
theorem rows (n : ℕ) (ω : Ω) (t : Bool) :
    let H := fun j u => Ratio.avg X (indicator g d j u) n ω
    let V := fun j u => Ratio.avg X (response g d y j u) n ω
    augmented H V e a t =
      Ratio.avg X (fun s => a (g s) t +
        (if d s = t then y s - a (g s) t else 0) / e (g s) t) n ω := by
  intro H V
  let term := fun (j : G) (s : S) =>
    (indicator g d j false s + indicator g d j true s) * a j t +
    (response g d y j t s - indicator g d j t s * a j t) / e j t
  have cell (j : G) : size H j * a j t + (V j t - H j t * a j t) / e j t =
      (∑ i ∈ range n, term j (X i ω)) / n := by
    simp only [size,H,V,Ratio.avg,term,sum_add_distrib,sum_sub_distrib,
      ← sum_mul,div_eq_mul_inv]
    ring
  have row (s : S) : (∑ j, term j s) =
      a (g s) t + (if d s = t then y s - a (g s) t else 0) / e (g s) t := by
    rw [sum_eq_single (g s)]
    · cases h : d s <;> cases t <;> simp [term,response,indicator,h]
    · intro j _ hj
      simp [term,response,indicator,Ne.symm hj]
    · simp
  unfold augmented prediction residual
  rw [← sum_add_distrib]
  simp_rw [cell]
  rw [← sum_div,sum_comm]
  simp_rw [row]
  rfl

/-- The two arm probabilities sum to the stratum probability. -/
theorem total (h : Design P (X 0) g d y Y r m)
    (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hd : ∀ j t, Measurable (indicator g d j t)) : ∑ j, size r j = 1 := by
  have hi (j t) : Integrable (fun ω => indicator g d j t (X 0 ω)) P := by
    apply (integrable_const (μ := P) (1:ℝ)).mono'
      (((hd j t).comp_aemeasurable (idn 0).aemeasurable_fst).aestronglyMeasurable)
    filter_upwards with ω
    simp only [Function.comp_apply,indicator]
    split <;> simp
  have each (ω : Ω) :
      (∑ j, (indicator g d j false (X 0 ω) + indicator g d j true (X 0 ω))) = 1 := by
    cases hω : d (X 0 ω) <;> simp [indicator,hω]
  have int := integral_finsetSum
    (f := fun j ω => indicator g d j false (X 0 ω) + indicator g d j true (X 0 ω))
    univ (μ := P) (fun j _ => (hi j false).add (hi j true))
  simp only [each,integral_add (hi _ _) (hi _ _),h.mass] at int
  simpa [size] using int.symm

/-- Fitted functions can use the same data. The probability limit is
    required positive even when the outcome limit is correct. -/
theorem iid (h : Design P (X 0) g d y Y r m)
    (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hd : ∀ j t, Measurable (indicator g d j t)) (hy : Measurable y)
    (iy : Integrable (y ∘ X 0) P)
    (he : ∀ j t, 0 < e j t) (correct : Correct r m e a)
    (F B : Ω → ℕ → G → Bool → ℝ)
    (ce : ∀ᵐ ω ∂P, ∀ j t, Tendsto (fun n => F ω n j t) atTop (𝓝 (e j t)))
    (ca : ∀ᵐ ω ∂P, ∀ j t, Tendsto (fun n => B ω n j t) atTop (𝓝 (a j t))) :
    ∀ᵐ ω ∂P,
      let H := fun n j t => Ratio.avg X (indicator g d j t) n ω
      let V := fun n j t => Ratio.avg X (response g d y j t) n ω
      let τ := ∫ v, Y true (X 0 v)-Y false (X 0 v) ∂P
      (∀ᶠ n in atTop, ∀ j t, 0 < F ω n j t) ∧
      Tendsto (fun n => contrast (augmented (H n) (V n) (F ω n) (B ω n))) atTop (𝓝 τ) ∧
      ((∀ᶠ n in atTop, ∀ t, residual (H n) (V n) (F ω n) (B ω n) t = 0) →
        Tendsto (fun n => adjust (H n) (B ω n)) atTop (𝓝 τ)) ∧
      ((∀ j t, e j t = r j t / size r j) →
        (∀ᶠ n in atTop, ∀ t, 0 < ∑ j, H n j t / F ω n j t) ∧
        Tendsto (fun n => contrast (weighted (H n) (V n) (F ω n))) atTop (𝓝 τ)) := by
  filter_upwards [cellLaws ind idn g d y hd hy iy r m h.mass (observedMean h),ce,ca]
    with ω hw hf hb
  intro H V τ
  have pred (u v : G → Bool → ℝ) : contrast (prediction u v) = adjust u v := by
    simp [gap,contrast,prediction,adjust,mul_sub,sum_sub_distrib]
  have target : prediction r m true - prediction r m false = τ :=
    (pred r m).trans (causal h)
  have u := armLimit r m e a H V (F ω) (B ω) h.positive he correct
    (fun j t => (hw j t).1) (fun j t => (hw j t).2) hf hb
  have diff := (u true).sub (u false)
  rw [target] at diff
  refine ⟨Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun t =>
    (hf j t).eventually_const_lt (he j t),diff,?_,?_⟩
  · intro hz
    apply diff.congr'
    filter_upwards [hz] with n hn
    rw [← pred]
    simp [contrast,augmented,hn]
  · intro hp
    have w := ipwLimit r m H V (F ω) h.positive (total r m h idn hd)
      (fun j t => (hw j t).1) (fun j t => (hw j t).2) (by simp_rw [← hp]; exact hf)
    have z := (w true).2.sub (w false).2
    rw [target] at z
    exact ⟨Filter.eventually_all.mpr fun t => (w t).1,z⟩

end TopicsSampling.TreatmentLaw
