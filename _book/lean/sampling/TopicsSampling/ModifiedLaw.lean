module
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set

namespace TopicsSampling.Modified

variable {X D : Type*} [MeasurableSpace X] [MeasurableSpace D]

/-- Transport null sets through a common transition. -/
theorem transition (K : Kernel D X) {p q : Measure D} (h : q ≪ p) :
    (K ∘ₘ q) ≪ (K ∘ₘ p) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hp => ?_
  have a : ∀ᵐ x ∂(K ∘ₘ p), x ∈ sᶜ := by simpa [ae_iff] using hp
  have b := Measure.ae_comp_of_ae_ae (κ:=K) (μ:=q) (p:=fun x => x ∈ sᶜ)
    hs.compl (h.ae_le (Measure.ae_ae_of_ae_comp a))
  simpa [ae_iff] using b

/-- X contains the history, the natural dose and any fresh policy
    draw. D contains the history and the action actually taken.
    At the endpoint X also records the response. P and Q are the
    successive observed and intervened laws. K generates the next
    state including its *natural* dose. The common conditional law
    on reached histories is the causal transport assumption. -/
structure Schedule (n : ℕ) (P Q : ℕ → Measure X) (obs act : ℕ → X → D)
    (K : ℕ → Kernel D X) : Prop where
  start : Q 0 = P 0
  measurable : ∀ t < n, Measurable (act t)
  observed : ∀ t < n, P (t+1) = K t ∘ₘ (P t).map (obs t)
  overlap : ∀ t < n, (P t).map (act t) ≪ (P t).map (obs t)
  transport : ∀ t < n, Q (t+1) = K t ∘ₘ (Q t).map (act t)

variable {n : ℕ} {P Q : ℕ → Measure X} {obs act : ℕ → X → D} {K : ℕ → Kernel D X}

/-- The per-visit shift condition propagates to the whole history. -/
theorem reachable (s : Schedule n P Q obs act K) (t : ℕ) (h : t ≤ n) : Q t ≪ P t := by
  induction t with
  | zero => rw [s.start]
  | succ k ih =>
    rw [s.transport k h,s.observed k h]
    exact transition _ (((ih (by omega)).map (s.measurable k h)).trans (s.overlap k h))

theorem actions (s : Schedule n P Q obs act K) (t : ℕ) (h : t < n) :
    (Q t).map (act t) ≪ (P t).map (obs t) :=
  ((reachable s t h.le).map (s.measurable t h)).trans (s.overlap t h)

/-- The next regression need only be specified almost everywhere
    under the observed action law. Its policy evaluation is integrable
    once the continuation is integrable under the next policy law. -/
theorem step (s : Schedule n P Q obs act K) {t : ℕ} (h : t < n)
    {m : D → ℝ} {V : X → ℝ} (iv : Integrable V (Q (t+1)))
    (reg : ∀ᵐ y ∂(P t).map (obs t), m y = ∫ x, V x ∂K t y) :
    Integrable (m ∘ act t) (Q t) ∧
    (∫ x, V x ∂Q (t+1)) = ∫ x, m (act t x) ∂Q t := by
  rw [s.transport t h,Measure.comp_eq_comp_const_apply] at iv ⊢
  have eq := (actions s t h).ae_le reg
  have i : Integrable m ((Q t).map (act t)) :=
    iv.integral_comp.congr (EventuallyEq.symm eq)
  refine ⟨i.comp_measurable (s.measurable t h),?_⟩
  rw [Kernel.integral_comp iv,Kernel.const_apply,
    ← integral_map (s.measurable t h).aemeasurable i.aestronglyMeasurable]
  exact integral_congr_ae (EventuallyEq.symm eq)

/-- Equation 3 for an arbitrary finite horizon. The regression is
    evaluated at the modified action before passing it back a step.
    The last value is the endpoint, not another treatment regression. -/
theorem identify (s : Schedule n P Q obs act K) (m : ℕ → D → ℝ) (V : ℕ → X → ℝ)
    (last : Integrable (V n) (Q n))
    (reg : ∀ t < n, ∀ᵐ y ∂(P t).map (obs t), m t y = ∫ x, V (t+1) x ∂K t y)
    (shift : ∀ t < n, V t =ᵐ[P t] m t ∘ act t) :
    Integrable (V 0) (P 0) ∧ (∫ x, V n x ∂Q n) = ∫ x, V 0 x ∂P 0 := by
  have back (t : ℕ) (ht : t ≤ n) :
      Integrable (V t) (Q t) ∧ (∫ x, V n x ∂Q n) = ∫ x, V t x ∂Q t := by
    induction ht using Nat.decreasingInduction with
    | self => exact ⟨last,rfl⟩
    | of_succ t h ih =>
      have e := (reachable s t h.le).ae_eq (shift t h)
      obtain ⟨i,a⟩ := step s h ih.1 (reg t h)
      exact ⟨i.congr e.symm,ih.2.trans (a.trans (integral_congr_ae e.symm))⟩
  rw [← s.start]
  exact back 0 (Nat.zero_le n)

/-- Integrate the conditional simulation response after averaging
    the two Bernoulli decisions. X is baseline, e is the intermediate
    covariate shock. p and q are the retained action probabilities
    after averaging the policy coins conditional on X and e. -/
theorem mean (P : Measure X) (x e p q : X → ℝ)
    (ix : Integrable x P) (ie : Integrable e P)
    (ip : Integrable p P) (iq : Integrable q P)
    (base : (∫ z, x z ∂P) = 1/2) (noise : (∫ z, e z ∂P) = 0) :
    (∫ z, (0.25*x z + e z) + (0.9*p z + q z) ∂P) =
      0.125 + 0.9*(∫ z, p z ∂P) + (∫ z, q z ∂P) := by
  erw [integral_add ((ix.const_mul 0.25).add ie) ((ip.const_mul 0.9).add iq),
    integral_add (ix.const_mul 0.25) ie,integral_add (ip.const_mul 0.9) iq,
    integral_const_mul,integral_const_mul,base,noise]
  ring

/-- Halving each natural success probability independently. The
    second probability is the same after either first action because
    its index cancels in this design. -/
theorem halfMean (P : Measure X) (x e p q : X → ℝ)
    (ix : Integrable x P) (ie : Integrable e P)
    (ip : Integrable p P) (iq : Integrable q P)
    (base : (∫ z, x z ∂P) = 1/2) (noise : (∫ z, e z ∂P) = 0) :
    (∫ z, (0.25*x z + e z) + (0.9*(0.5*p z) + 0.5*q z) ∂P) =
      0.125 + 0.45*(∫ z, p z ∂P) + 0.5*(∫ z, q z ∂P) := by
  rw [mean P x e _ _ ix ie (ip.const_mul 0.5) (iq.const_mul 0.5) base noise,
    integral_const_mul, integral_const_mul]
  ring

end TopicsSampling.Modified
