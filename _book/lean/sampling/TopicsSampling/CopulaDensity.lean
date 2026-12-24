module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TopicsSampling.Copula
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

theorem transport {F : X → Y} {c : Y → ℝ≥0∞} (h : Measurable F) (m : Measurable c) :
    (μ.withDensity (c ∘ F)).map F = (μ.map F).withDensity c := by
  ext s hs
  rw [Measure.map_apply h hs,withDensity_apply _ (h hs),withDensity_apply _ hs,
    setLIntegral_map hs m h]
  rfl

/-- A measurable decoder recovers both coordinates almost surely.
    This allows marginal CDFs to be flat off their supports. -/
theorem recover {F : X → Y} {G : Y → X} {c : Y → ℝ≥0∞} {P : Measure X}
    (h : Measurable F) (g : Measurable G) (m : Measurable c)
    (left : ∀ᵐ x ∂μ, G (F x) = x) (right : ∀ᵐ x ∂P, G (F x) = x)
    (e : P.map F = (μ.map F).withDensity c) : P = μ.withDensity (c ∘ F) := by
  have r : (P.map F).map G = P := by
    rw [Measure.map_map g h,Measure.map_congr (show G ∘ F =ᵐ[P] id from right),Measure.map_id]
  have l : G ∘ F =ᵐ[μ.withDensity (c ∘ F)] id := (withDensity_absolutelyContinuous μ (c ∘ F)).ae_le left
  rw [e,← transport h m,Measure.map_map g h,Measure.map_congr l,Measure.map_id] at r
  exact r.symm

def unit := volume.restrict (Icc (0:ℝ) 1)

/-- Equation 2. F and G are the marginal rank maps, U and V their
    quantile maps. P transformed by the two ranks has copula density c.
    We use the product of the reference measures for the joint density. -/
theorem density [SFinite ν] {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    {F : X → ℝ} {G : Y → ℝ} {U : ℝ → X} {V : ℝ → Y}
    {P : Measure (X × Y)} {c : ℝ × ℝ → ℝ≥0∞}
    [IsProbabilityMeasure (ν.withDensity g)]
    (mf : Measurable f) (mg : Measurable g) (mc : Measurable c)
    (hF : Measurable F) (hG : Measurable G) (u : Measurable U) (v : Measurable V)
    (x : (μ.withDensity f).map F = unit) (y : (ν.withDensity g).map G = unit)
    (a : ∀ᵐ z ∂(μ.withDensity f).prod (ν.withDensity g), U (F z.1) = z.1 ∧ V (G z.2) = z.2)
    (b : ∀ᵐ z ∂P, U (F z.1) = z.1 ∧ V (G z.2) = z.2)
    (cop : P.map (Prod.map F G) = (unit.prod unit).withDensity c) :
    P = (μ.prod ν).withDensity (fun z => f z.1 * g z.2 * c (F z.1,G z.2)) := by
  have e : P.map (Prod.map F G) =
      (((μ.withDensity f).prod (ν.withDensity g)).map (Prod.map F G)).withDensity c := by
    rw [← Measure.map_prod_map _ _ hF hG,x,y,cop]
  have d := recover (hF.prodMap hG) (u.prodMap v) mc
    (a.mono fun _ h => Prod.ext h.1 h.2) (b.mono fun _ h => Prod.ext h.1 h.2) e
  rw [prod_withDensity mf mg,← withDensity_mul _
    (show Measurable (fun z : X × Y => f z.1 * g z.2) from
      (mf.comp measurable_fst).mul (mg.comp measurable_snd)) (mc.comp (hF.prodMap hG))] at d
  exact d

/-- At each intervention level the first integral constraint preserves the
    baseline law. The other preserves the specified intervention margin. -/
theorem margins [SFinite μ] [SFinite ν] {c : X × Y → ℝ≥0∞} (m : Measurable c)
    (r : ∀ᵐ x ∂μ, ∫⁻ y, c (x,y) ∂ν = 1)
    (s : ∀ᵐ y ∂ν, ∫⁻ x, c (x,y) ∂μ = 1) :
    ((μ.prod ν).withDensity c).map Prod.fst = μ ∧
    ((μ.prod ν).withDensity c).map Prod.snd = ν := by
  constructor
  · ext t ht
    have h : MeasurableSet ((Prod.fst : X × Y → _) ⁻¹' t) := measurable_fst ht
    rw [Measure.map_apply measurable_fst ht, withDensity_apply c h,
      ← lintegral_indicator h, lintegral_prod _ (m.indicator h).aemeasurable,
      ← lintegral_indicator_one ht]
    apply lintegral_congr_ae
    filter_upwards [r] with x hx
    by_cases a : x ∈ t <;> simp [Set.indicator,a,hx]
  · ext t ht
    have h : MeasurableSet ((Prod.snd : X × Y → _) ⁻¹' t) := measurable_snd ht
    rw [Measure.map_apply measurable_snd ht, withDensity_apply c h,
      ← lintegral_indicator h, lintegral_prod_symm _ (m.indicator h).aemeasurable,
      ← lintegral_indicator_one ht]
    apply lintegral_congr_ae
    filter_upwards [s] with y hy
    by_cases a : y ∈ t <;> simp [Set.indicator,a,hy]

end
end TopicsSampling.Copula
