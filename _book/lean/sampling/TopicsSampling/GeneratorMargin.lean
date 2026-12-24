module
public import TopicsSampling.OrdinalLaw
public import TopicsSampling.EnergyVector

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real
namespace TopicsSampling.Generator
noncomputable section

/-- At a fixed action, let P be the product of the covariate and latent
    noise laws. A separate network may add independent outcome noise ν.
    Exact population minimization for that action calibrates the margin. -/
theorem calibrated {S T Y E : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure S} [IsProbabilityMeasure P] {ν : Measure T} [SFinite ν]
    {G : Measure E} [IsProbabilityMeasure G] {η : S → E} {y : E × T → Y}
    (m : Measurable η) (h : Measurable y)
    (p : Integrable id G) (q : Integrable η P)
    (fit : Energy.risk G (P.map η) ≤ Energy.risk G G) :
    (P.prod ν).map (fun z => y (η z.1,z.2)) = (G.prod ν).map y := by
  have : IsProbabilityMeasure (P.map η) := by
    constructor
    rw [Measure.map_apply m MeasurableSet.univ]
    simp
  have j : Integrable id (P.map η) := (integrable_map_measure (by fun_prop) m.aemeasurable).mpr q
  obtain ⟨b,e⟩ := Energy.optimal p j
  have r := e.mp (le_antisymm fit b)
  have a := Measure.map_prod_map P ν m measurable_id
  rw [Measure.map_id,← r] at a
  rw [a,Measure.map_map h (m.prodMap measurable_id)]
  rfl

/-- Equality of the data-to-model and model-to-model mean distances
    is the population version of one stopping condition. -/
theorem stop (p q : ℝ) :
    p*(1-q)+(1-p)*q = 2*q*(1-q) ↔ p = q ∨ q = 1/2 := by
  rw [← sub_eq_zero,show p*(1-q)+(1-p)*q-2*q*(1-q) = (p-q)*(1-2*q) by ring,
    mul_eq_zero,sub_eq_zero]
  exact or_congr Iff.rfl ⟨by intro; linarith,by intro; linarith⟩

theorem sigmoid (z : ℝ) : 1/2 < 1/(1+exp (-z)) ↔ 0 < z := by
  rw [div_lt_div_iff₀ (by norm_num) (by positivity),← neg_lt_zero,← exp_lt_one_iff]
  constructor <;> intro <;> linarith

open TopicsSampling.Ordinal

theorem chance (d : ℝ) : normal.real {u | 0 < d+u} = Φ d := by
  have sym : normal.map (fun x => -x) = normal := by simp [normal,gaussianReal_map_neg]
  have z : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have e : {u : ℝ | 0 < d+u} = (fun x => -x) ⁻¹' Iio d := by
    ext u
    simp only [mem_ofPred_eq,mem_preimage,mem_Iio]
    constructor <;> intro <;> linarith
  rw [e,← map_measureReal_apply (by fun_prop) measurableSet_Iio,sym,
    measureReal_congr Iio_ae_eq_Iic]
  rfl

theorem half : Φ 0 = 1/2 := by
  have q := chance 0
  have c : {u : ℝ | 0 < 0+u} = (Iic (0:ℝ))ᶜ := by ext; simp
  rw [c,probReal_compl_eq_one_sub measurableSet_Iic] at q
  unfold Φ at *
  linarith

theorem specified (d : ℝ) :
    normal.real {u | 1/2 < 1/(1+exp (-(d+u)))} -
    normal.real {u | 1/2 < 1/(1+exp (-u))} = Φ d - 1/2 := by
  simp only [sigmoid,chance]
  have h := chance 0
  simp only [zero_add,half] at h
  rw [h]

end
end TopicsSampling.Generator
