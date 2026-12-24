module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
namespace TopicsSampling.History

variable {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H K G : MeasurableSpace Ω} {s t : Set Ω} {f g : Ω → ℝ}

/-- Transport equality of baseline regressions from followers of an
    action to histories where the action has positive probability. -/
theorem support (mt : MeasurableSet[M] t)
    (mf : StronglyMeasurable[H] f) (mg : StronglyMeasurable[H] g)
    (i : Integrable f P) (j : Integrable g P)
    (pos : ∀ᵐ w ∂P, w ∈ s → 0 < P[t.indicator (fun _ => (1:ℝ)) | H] w)
    (eq : ∀ᵐ w ∂P, w ∈ t → f w = g w) :
    ∀ᵐ w ∂P, w ∈ s → f w = g w := by
  let d := t.indicator (fun _ => (1:ℝ))
  have h (q : Ω → ℝ) : q*d = t.indicator q := by
    ext w
    by_cases hw : w ∈ t <;> simp [d,hw]
  have a : Integrable d P := (integrable_const _).indicator mt
  have b : Integrable (f*d) P := by rw [h]; exact i.indicator mt
  have c : Integrable (g*d) P := by rw [h]; exact j.indicator mt
  have k : f*d =ᵐ[P] g*d := by
    rw [h,h]
    filter_upwards [eq] with w hw
    by_cases ht : w ∈ t
    · simp [ht,hw ht]
    · simp [ht]
  have r := (condExp_mul_of_stronglyMeasurable_left mf b a).symm.trans
    ((condExp_congr_ae k).trans (condExp_mul_of_stronglyMeasurable_left mg c a))
  filter_upwards [pos,r] with w hw he hs
  exact mul_right_cancel₀ (hw hs).ne' he

/-- H and K are the observed histories immediately before and after
    the action. G is next visit's history. The follower event belongs to K.
    Y is the potential outcome under the specified full regime. -/
theorem step (Y : Ω → ℝ) (kg : K ≤ G) (gm : G ≤ M)
    (mt : MeasurableSet[K] t)
    (mf : StronglyMeasurable[H] f) (i : Integrable f P) (j : Integrable g P)
    (pos : ∀ᵐ w ∂P, w ∈ s → 0 < P[t.indicator (fun _ => (1:ℝ)) | H] w)
    (exchange : ∀ᵐ w ∂P, w ∈ t → P[Y | K] w = P[Y | H] w)
    (reg : ∀ᵐ w ∂P, w ∈ t → P[g | K] w = f w)
    (next : ∀ᵐ w ∂P, w ∈ t → P[Y | G] w = g w) :
    ∀ᵐ w ∂P, w ∈ s → P[Y | H] w = f w := by
  have h : t.indicator P[Y | G] =ᵐ[P] t.indicator g := by
    filter_upwards [next] with w he
    by_cases hw : w ∈ t
    · simp [hw,he hw]
    · simp [hw]
  have a := (condExp_indicator integrable_condExp mt).symm.trans
    ((condExp_congr_ae h).trans (condExp_indicator j mt))
  apply support (M:=M) (P:=P) (H:=H) ((kg.trans gm) _ mt) stronglyMeasurable_condExp mf integrable_condExp i pos
  filter_upwards [exchange,reg,a,condExp_condExp_of_le (f:=Y) (μ:=P) kg gm] with w ex r k tower ht
  rw [indicator_of_mem ht,indicator_of_mem ht,tower] at k
  exact (ex ht).symm.trans (k.trans (r ht))

/-- Any finite number of treatment decisions with arbitrary measurable
    histories. F(k) means adherence to the first k decisions. H(n)
    includes the observed endpoint Q(n). Positivity is local to the
    regime and does not require a uniform bound. -/
theorem longitudinal (n : ℕ) (H K : ℕ → MeasurableSpace Ω) (F : ℕ → Set Ω)
    (Q : ℕ → Ω → ℝ) (Y : Ω → ℝ) (iy : Integrable Y P)
    (hm : ∀ k ≤ n, H k ≤ M)
    (kg : ∀ k < n, K k ≤ H (k+1))
    (init : F 0 = univ) (mt : ∀ k < n, MeasurableSet[K k] (F (k+1)))
    (last : MeasurableSet[H n] (F n))
    (mq : ∀ k ≤ n, StronglyMeasurable[H k] (Q k)) (iq : ∀ k ≤ n, Integrable (Q k) P)
    (consistency : ∀ᵐ w ∂P, w ∈ F n → Y w = Q n w)
    (positivity : ∀ k < n, ∀ᵐ w ∂P, w ∈ F k →
      0 < P[(F (k+1)).indicator (fun _ => (1:ℝ)) | H k] w)
    (exchange : ∀ k < n, ∀ᵐ w ∂P, w ∈ F (k+1) → P[Y | K k] w = P[Y | H k] w)
    (reg : ∀ k < n, ∀ᵐ w ∂P, w ∈ F (k+1) → P[Q (k+1) | K k] w = Q k w) :
    (∫ w, Y w ∂P) = ∫ w, Q 0 w ∂P := by
  have endeq : (F n).indicator Y =ᵐ[P] (F n).indicator (Q n) := by
    filter_upwards [consistency] with w hw
    by_cases a : w ∈ F n
    · simp [a,hw a]
    · simp [a]
  have e := (condExp_indicator iy last).symm.trans
    ((condExp_congr_ae endeq).trans (condExp_indicator (iq n le_rfl) last))
  rw [condExp_of_stronglyMeasurable (hm n le_rfl) (mq n le_rfl) (iq n le_rfl)] at e
  have back (k : ℕ) (hk : k ≤ n) : ∀ᵐ w ∂P, w ∈ F k → P[Y | H k] w = Q k w := by
    induction hk using Nat.decreasingInduction with
    | self =>
      filter_upwards [e] with w he hw
      simpa [hw] using he
    | of_succ k h ih =>
      exact step (M:=M) Y (kg k h) (hm (k+1) h) (mt k h)
        (mq k h.le) (iq k h.le) (iq (k+1) h) (positivity k h) (exchange k h) (reg k h) ih
  rw [← integral_condExp (μ:=P) (f:=Y) (hm 0 (Nat.zero_le n))]
  apply integral_congr_ae
  filter_upwards [back 0 (Nat.zero_le n)] with w hw
  exact hw (by simp [init])

/-- Under a standard normal dose even a point with positive density
    has probability zero. Two deterministic response schedules can
    agree on observed data almost surely and disagree at this dose. -/
theorem point (a : ℝ) :
    0 < gaussianPDFReal 0 1 a ∧
    ∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧
      f =ᵐ[gaussianReal 0 1] g ∧ f a ≠ g a := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine ⟨gaussianPDFReal_pos _ _ _ one_ne_zero,fun _ => 0,
    ({a}:Set ℝ).indicator (fun _ => 1),measurable_const,
    measurable_const.indicator (measurableSet_singleton _),?_,by simp⟩
  have e : ∀ᵐ x ∂gaussianReal 0 1, x ≠ a := by simp [ae_iff]
  filter_upwards [e] with x hx
  simp [hx]

end TopicsSampling.History
