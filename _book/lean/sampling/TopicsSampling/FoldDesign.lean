module
public import TopicsSampling.FoldRisk
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace TopicsSampling.Fold

variable {Ω T S : Type*} [MeasurableSpace Ω] [A : MeasurableSpace T] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} [IsProbabilityMeasure μ]
    {t : Ω → T} {x y : Ω → S}

/-- For any event determined by training, integrate a function of the
    training sample and a fresh validation row. -/
theorem joint (mt : Measurable t) (mx : Measurable x)
    (law : P.map (fun w => (t w,x w)) = (P.map t).prod μ)
    (f : T × S → ℝ) (i : Integrable f ((P.map t).prod μ))
    (s : Set Ω) (ms : MeasurableSet[A.comap t] s) :
    (∫ w in s, f (t w,x w) ∂P) = ∫ w in s, (∫ z, f (t w,z) ∂μ) ∂P := by
  obtain ⟨u,hu,rfl⟩ := ms
  let g := fun w => (t w,x w)
  have mg : Measurable g := mt.prodMk mx
  have p : g ⁻¹' (u ×ˢ (univ : Set S)) = t ⁻¹' u := by ext; simp [g]
  have a := setIntegral_map (μ:=P) (g:=g) (f:=f) (hu.prod MeasurableSet.univ)
    (by rw [show P.map g = _ from law]; exact i.aestronglyMeasurable) mg.aemeasurable
  rw [p,show P.map g = _ from law,setIntegral_prod _ i.integrableOn] at a
  simp only [setIntegral_univ] at a
  exact a.symm.trans (setIntegral_map hu i.integral_prod_left.aestronglyMeasurable mt.aemeasurable)

/-- A fitted error d(t,z), centered over fresh validation rows, has the
    same conditional second moment for every row held out of this fit. -/
theorem diagonal (mt : Measurable t) (mx : Measurable x)
    (law : P.map (fun w => (t w,x w)) = (P.map t).prod μ)
    (d : T → S → ℝ) (i : Integrable (fun z : T × S => d z.1 z.2 ^ 2) ((P.map t).prod μ))
    (s : Set Ω) (ms : MeasurableSet[A.comap t] s) :
    (∫ w in s, d (t w) (x w) * d (t w) (x w) ∂P) =
      ∫ w in s, (∫ z, d (t w) z ^ 2 ∂μ) ∂P := by
  simpa only [sq] using joint mt mx law _ i s ms

/-- The pair law only concerns two rows in the same validation fold. -/
theorem pair (mt : Measurable t) (mx : Measurable x) (my : Measurable y)
    (law : P.map (fun w => (t w,x w,y w)) = (P.map t).prod (μ.prod μ))
    (d : T → S → ℝ)
    (i : Integrable (fun z : T × S × S => d z.1 z.2.1 * d z.1 z.2.2)
      ((P.map t).prod (μ.prod μ)))
    (center : ∀ a, ∫ z, d a z ∂μ = 0) (s : Set Ω) (ms : MeasurableSet[A.comap t] s) :
    (∫ w in s, d (t w) (x w) * d (t w) (y w) ∂P) = 0 := by
  have a := joint mt (mx.prodMk my) law _ i s ms
  simp only [integral_prod_mul,center,mul_zero,integral_zero] at a
  exact a

/-- Centering the fitted-minus-oracle discrepancy cannot increase its
    second moment. The removed mean is its conditional drift. -/
theorem center (f : S → ℝ) (i : MemLp f 2 μ) :
    let b := ∫ z, f z ∂μ
    (∫ z, f z-b ∂μ) = 0 ∧
    (∫ z, (f z-b)^2 ∂μ) ≤ ∫ z, f z ^ 2 ∂μ := by
  intro b
  have h := i.integrable (by norm_num)
  constructor
  · rw [integral_sub h (integrable_const _)]
    simp [b]
  simp_rw [sub_sq]
  have ie : Integrable (fun z => f z ^ 2 - 2 * f z * b) μ :=
    i.integrable_sq.sub ((h.const_mul 2).mul_const b)
  rw [integral_add ie (integrable_const _),
      integral_sub i.integrable_sq ((h.const_mul 2).mul_const b),integral_mul_const,
      integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold b
  nlinarith [sq_nonneg (∫ z, f z ∂μ)]

end TopicsSampling.Fold
