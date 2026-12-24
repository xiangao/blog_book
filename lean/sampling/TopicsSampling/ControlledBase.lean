module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Independence.Integration

/- Adapted from CausalEconometricsLean at 7d995aa, oracle-clt/ProfileInference.
   GFormulaStep (selected, remove), GFormulaExchange (factor, ofIndependent),
   MediationCell (identify, standardize), MediationControlled (controlled).
   Only the local namespace, imports and selection of declarations differ. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
namespace TopicsSampling.Controlled
noncomputable section
variable {Ω : Type} {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P] {Y W Q : Ω → ℝ} {s : Set Ω}

def propensity (P : Measure Ω) (G : MeasurableSpace Ω) (s : Set Ω) :=
  P[s.indicator (fun _ => (1:ℝ)) | G]

/-- Conditional mean exchangeability for the chosen treatment. -/
def exchange (P : Measure Ω) (G : MeasurableSpace Ω) (s : Set Ω) (Y : Ω → ℝ) :=
  P[s.indicator Y | G] =ᵐ[P] @propensity Ω m P G s * P[Y | G]

/-- Translate a regression computed among those who took the specified
action into a probability-weighted equation under the pre-action law. -/
theorem selected (g : G ≤ m) (hs : MeasurableSet s)
    (y : Integrable Y (P.restrict s)) (q : Measurable[G] Q)
    (reg : (P.restrict s)[Y | G] =ᵐ[P.restrict s] Q) :
    P[s.indicator Y | G] =ᵐ[P] propensity P G s * Q := by
  have iy := (integrable_indicator_iff hs).mpr y
  have iq := (integrable_indicator_iff hs).mpr (integrable_condExp.congr reg)
  have e : P[s.indicator Y | G] =ᵐ[P] P[s.indicator Q | G] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq g iq
      (fun _ _ _ => integrable_condExp.integrableOn) _
      (stronglyMeasurable_condExp.aestronglyMeasurable)
    intro t ht _
    rw [setIntegral_condExp g iy ht,setIntegral_indicator hs,setIntegral_indicator hs,
      ← Measure.restrict_restrict (g t ht),← setIntegral_condExp g y ht]
    exact integral_congr_ae (ae_restrict_of_ae reg)
  have eq : s.indicator Q = s.indicator (fun _ => (1:ℝ)) * Q := by
    ext x
    by_cases h : x ∈ s <;> simp [h]
  rw [eq] at e iq
  exact e.trans (condExp_mul_of_stronglyMeasurable_right q.stronglyMeasurable iq
    ((integrable_const _).indicator hs))

theorem remove (g : G ≤ m) (hs : MeasurableSet s)
    (y : Integrable Y P) (q : Measurable[G] Q)
    (reg : (P.restrict s)[Y | G] =ᵐ[P.restrict s] Q)
    (ex : exchange P G s Y) (pos : ∀ᵐ ω ∂P, 0 < propensity P G s ω) :
    P[Y | G] =ᵐ[P] Q := by
  have e := ex.symm.trans (selected g hs y.restrict q reg)
  filter_upwards [pos,e] with ω h p
  exact mul_left_cancel₀ h.ne' p

/-- Apply conditional independence to the indicator of the prescribed
action and the regime outcome. -/
theorem factor [StandardBorelSpace Ω] (g : G ≤ m)
    (f : Ω → ℝ) (mf : Measurable f) (my : Measurable Y)
    (fi : Integrable f P) (yi : Integrable Y P) (prod : Integrable (f*Y) P)
    (ind : CondIndepFun G g f Y P) :
    P[f * Y | G] =ᵐ[P] P[f | G] * P[Y | G] := by
  have e := (condIndepFun_iff_map_prod_eq_prod_map_map mf my).mp ind
  filter_upwards [ae_of_ae_trim g e,condExp_ae_eq_integral_condExpKernel g fi,
    condExp_ae_eq_integral_condExpKernel g yi,condExp_ae_eq_integral_condExpKernel g prod]
    with ω h a b c
  rw [Pi.mul_apply,a,b,c]
  rw [Kernel.prod_apply,Kernel.map_apply _ mf,Kernel.map_apply _ my,
    Kernel.map_apply _ (mf.prodMk my)] at h
  have z := (indepFun_iff_map_prod_eq_prod_map_map mf.aemeasurable my.aemeasurable).mpr h
  exact z.integral_mul_eq_mul_integral mf.stronglyMeasurable.aestronglyMeasurable
    my.stronglyMeasurable.aestronglyMeasurable

theorem ofIndependent [StandardBorelSpace Ω] (g : G ≤ m) (hs : MeasurableSet s)
    (my : Measurable Y) (iy : Integrable Y P)
    (ind : CondIndepFun G g (s.indicator (fun _ => (1:ℝ))) Y P) :
    exchange P G s Y := by
  have e : s.indicator Y = s.indicator (fun _ => (1:ℝ)) * Y := by
    ext x
    by_cases h : x ∈ s <;> simp [h]
  unfold exchange propensity
  rw [e]
  exact factor g _ (measurable_const.indicator hs) my ((integrable_const _).indicator hs)
    iy (e ▸ iy.indicator hs) ind

end
noncomputable section
variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {Y V : Ω → ℝ}

/-- A and B are the events that the subject receives the specified treatment
and mediator levels. The second exchangeability condition is within arm A. -/
structure Cell (P : @Measure Ω m) (G : MeasurableSpace Ω) (A B : Set Ω) (Y V : Ω → ℝ) : Prop where
  sub : G ≤ m
  arm : MeasurableSet[m] A
  med : MeasurableSet[m] B
  obs : Integrable Y P
  pot : Integrable V P
  consistent : V =ᵐ[(P.restrict A).restrict B] Y
  stage1 : @exchange Ω m P G A V
  stage2 : @exchange Ω m (P.restrict A) G B V
  pos1 : ∀ᵐ x ∂P, 0 < @propensity Ω m P G A x
  pos2 : ∀ᵐ x ∂P.restrict A, 0 < @propensity Ω m (P.restrict A) G B x

def outcome (P : @Measure Ω m) (G : MeasurableSpace Ω) (A B : Set Ω) (Y : Ω → ℝ) :=
  ((P.restrict A).restrict B)[Y | G]

namespace Cell
variable (h : Cell P G A B Y V)
include h

theorem identify : P[V | G] =ᵐ[P] outcome P G A B Y := by
  have q : Measurable[G] (outcome P G A B Y) := stronglyMeasurable_condExp.measurable
  apply remove h.sub h.arm h.pot q _ h.stage1 h.pos1
  exact remove h.sub h.med h.pot.restrict q (condExp_congr_ae h.consistent) h.stage2 h.pos2

theorem standardize : (∫ x, outcome P G A B Y x ∂P) = ∫ x, V x ∂P :=
  (integral_congr_ae h.identify.symm).trans (integral_condExp h.sub)

variable {C : Set Ω} {W : Ω → ℝ} (g : Cell P G C B Y W)
include g

theorem controlled :
    (∫ x, outcome P G A B Y x - outcome P G C B Y x ∂P) = ∫ x, V x-W x ∂P := by
  rw [integral_sub (integrable_condExp.congr h.identify) (integrable_condExp.congr g.identify),
    h.standardize,g.standardize,integral_sub h.pot g.pot]

end Cell
end
end TopicsSampling.Controlled

namespace TopicsSampling.Controlled

/-- Adapted from DoseSpike.diagonalTrap in the same Book 2 revision.
    Here the entire mediator law is diffuse, with no untreated atom. -/
theorem diagonalTrap {μ : Measure ℝ} [NullSingletonClass μ] :
    let H := fun d u : ℝ => if u = d then (1:ℝ) else 0
    (∀ d, H d =ᵐ[μ] fun _ => 0) ∧ (∀ u, H u u = 1) := by
  intro H
  constructor
  · intro d
    have outside : ∀ᵐ u ∂μ, u ≠ d := by
      rw [ae_iff]
      simp
    filter_upwards [outside] with u h
    simp [H,h]
  · intro u
    simp [H]

end TopicsSampling.Controlled
