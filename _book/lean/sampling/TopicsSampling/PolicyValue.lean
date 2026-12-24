module
public import TopicsSampling.HistoryLaw
public import TopicsSampling.Ratio

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TopicsSampling.Policy
noncomputable section

variable {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section
variable {H : MeasurableSpace Ω} {s : Set Ω} {u v : Ω → ℝ}

/-- H is the information allowed at the time of the decision. The policy
    treats exactly on s. Use potential outcomes u,v and a constant cost c. -/
def reward (u v : Ω → ℝ) (c : ℝ) (s : Set Ω) (w : Ω) :=
  v w + s.indicator (fun z => u z - v z - c) w

theorem value (h : H ≤ M) (m : MeasurableSet[H] s) (a : Integrable u P)
    (b : Integrable v P) (c : ℝ) :
    (∫ w, reward u v c s w ∂P) = (∫ w, v w ∂P) +
      ∫ w, s.indicator (P[(fun z => u z - v z - c) | H]) w ∂P := by
  have i : Integrable (fun z => u z - v z - c) P := (a.sub b).sub (integrable_const _)
  unfold reward
  rw [integral_add b (i.indicator (h _ m)),integral_indicator (h _ m),
      integral_indicator (h _ m),setIntegral_condExp h i m]

/-- Compare all policies measurable in the allowed information. A tie
    can be assigned either way. -/
theorem regret (h : H ≤ M) (m : MeasurableSet[H] s) (a : Integrable u P)
    (b : Integrable v P) (c : ℝ) :
    let g := P[(fun z => u z - v z - c) | H]
    let t := {z | 0 < g z}
    MeasurableSet[H] t ∧
    (∫ w, reward u v c t w ∂P) - (∫ w, reward u v c s w ∂P) =
      (∫ w, |t.indicator g w - s.indicator g w| ∂P) ∧
    (∫ w, reward u v c s w ∂P) ≤ (∫ w, reward u v c t w ∂P) := by
  intro g t
  have mg : Measurable[H] g := stronglyMeasurable_condExp.measurable
  have mt : MeasurableSet[H] t := measurableSet_lt measurable_const mg
  have ig : Integrable g P := integrable_condExp
  have d : (∫ w, reward u v c t w ∂P) - (∫ w, reward u v c s w ∂P) =
      ∫ w, |t.indicator g w - s.indicator g w| ∂P := by
    rw [value (M:=M) (H:=H) h mt a b c,value (M:=M) (H:=H) h m a b c,add_sub_add_left_eq_sub,
      ← integral_sub (ig.indicator (h _ mt)) (ig.indicator (h _ m))]
    apply integral_congr_ae
    filter_upwards with w
    apply Eq.symm
    apply abs_of_nonneg
    by_cases hs : w ∈ s <;> by_cases ht : 0 < g w <;>
      simp [hs,t,ht] <;> linarith
  refine ⟨mt,d,sub_nonneg.mp ?_⟩
  rw [d]
  exact integral_nonneg fun _ => abs_nonneg _

/-- R is the indicator of matching a fixed rule, Y its potential outcome.
    Consistency writes the observed matched outcome as R*Y. The moment e*m
    uses mean exchangeability. g is inverse working match probability and b
    the working mean. No uniform lower bound is needed if integrable. -/
theorem augmented (h : H ≤ M) (R Y e m g b : Ω → ℝ)
    (mg : StronglyMeasurable[H] g) (mb : StronglyMeasurable[H] b)
    (i : Integrable (fun w => R w * Y w) P) (j : Integrable R P)
    (ib : Integrable b P) (ibR : Integrable (fun w => b w * R w) P)
    (ir : Integrable (fun w => g w * (R w * Y w - b w * R w)) P)
    (matchProb : P[R | H] =ᵐ[P] e)
    (matchMean : P[(fun w => R w * Y w) | H] =ᵐ[P] fun w => e w * m w) :
    P[(fun w => b w + g w * (R w * Y w - b w * R w)) | H] =ᵐ[P]
      fun w => m w + (1-g w * e w)*(b w - m w) := by
  have ce := condExp_add (m:=H) ib ir
  rw [condExp_of_stronglyMeasurable h mb ib] at ce
  filter_upwards [ce,condExp_mul_of_stronglyMeasurable_left mg ir (i.sub ibR),
    condExp_sub (m:=H) i ibR,condExp_mul_of_stronglyMeasurable_left mb ibR j,
    matchProb,matchMean] with w a d f k p q
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply] at *
  change P[(fun w => b w + g w * (R w * Y w - b w * R w)) | H] w = _ at a
  change P[(fun w => g w * (R w * Y w - b w * R w)) | H] w = _ at d
  change P[(fun w => R w * Y w - b w * R w) | H] w = _ at f
  change P[(fun w => b w * R w) | H] w = _ at k
  rw [a,d,f,k,p,q]
  ring

end

open TopicsSampling.Ratio

omit [IsProbabilityMeasure P] in
/-- With a finite candidate list, iid evaluation rows and unbiased
    integrable scores, an empirical maximizer has vanishing excess loss.
    The maximizing index may depend on all the evaluation rows. -/
theorem finiteSearch {S D : Type*} [MeasurableSpace S] [Fintype D] (x : ℕ → Ω → S)
    (ind : iIndepFun x P) (idn : ∀ i, IdentDistrib (x i) (x 0) P P)
    (f : D → S → ℝ) (v : D → ℝ)
    (mf : ∀ d, Measurable (f d)) (i : ∀ d, Integrable (f d ∘ x 0) P)
    (correct : ∀ d, ∫ w, f d (x 0 w) ∂P = v d)
    (best : D) (opt : ∀ d, v d ≤ v best) (fit : ℕ → Ω → D)
    (maxim : ∀ n w, avg x (f best) n w ≤ avg x (f (fit n w)) n w) :
    ∀ᵐ w ∂P, Tendsto (fun n => v (fit n w)) atTop (𝓝 (v best)) := by
  filter_upwards [ae_all_iff.mpr fun d => average ind idn (mf d) (i d)] with w law
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have all : ∀ᶠ n in atTop, ∀ d, dist (avg x (f d) n w) (v d) < ε/2 := by
    apply eventually_all.mpr
    intro d
    rw [← correct d]
    exact Metric.tendsto_nhds.mp (law d) _ (half_pos he)
  filter_upwards [all] with n hn
  have a := hn best
  have b := hn (fit n w)
  rw [Real.dist_eq,abs_lt] at a b ⊢
  constructor <;> linarith [maxim n w,opt (fit n w)]

end
end TopicsSampling.Policy
