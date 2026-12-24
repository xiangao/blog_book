module
public import TopicsSampling.EnergyCut

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
namespace TopicsSampling.Energy
noncomputable section

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def disagree (P Q : Measure ℝ) (t : ℝ) :=
  cdf P t * (1-cdf Q t)+(1-cdf P t)*cdf Q t

theorem independent (t : ℝ) : (∫ z, cut z t ∂P.prod Q) = disagree P Q t := by
  let a := Iic t ×ˢ Ioi t
  let b := Ioi t ×ˢ Iic t
  have ma : MeasurableSet a := measurableSet_Iic.prod measurableSet_Ioi
  have mb : MeasurableSet b := measurableSet_Ioi.prod measurableSet_Iic
  have eq : (fun z => cut z t) = fun z => a.indicator 1 z + b.indicator (1 : ℝ × ℝ → ℝ) z := by
    ext z
    simp [cut,a,b,Set.indicator,and_comm]
  have c (M : Measure ℝ) [IsProbabilityMeasure M] : M.real (Ioi t) = 1-M.real (Iic t) := by
    rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic]
  have i : Integrable (a.indicator (1 : ℝ × ℝ → ℝ)) (P.prod Q) := (integrable_const 1).indicator ma
  have j : Integrable (b.indicator (1 : ℝ × ℝ → ℝ)) (P.prod Q) := (integrable_const 1).indicator mb
  rw [eq,integral_add i j,
    integral_indicator_one ma,integral_indicator_one mb]
  simp only [a,b,Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul]
  simp only [disagree,cdf_eq_real,← c]
  rfl

theorem gapCDF (p : Integrable id P) (q : Integrable id Q) :
    Integrable (disagree P Q) ∧ (∫ t, disagree P Q t) = gap P Q := by
  have i (a b : ℝ) : Integrable ((Ico a b).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  have n (z : ℝ × ℝ) (t : ℝ) : 0 ≤ cut z t := by
    simp only [cut,Set.indicator,Pi.one_apply]
    split_ifs <;> norm_num
  have h := split p q measurableCut n (fun z => ((i z.1 z.2).add (i z.2 z.1))) 1 length
  simpa only [independent,one_mul] using h

theorem excess (p : Integrable id P) (q : Integrable id Q) :
    Integrable (fun t => (cdf P t-cdf Q t)^2) ∧
      risk P Q-risk P P = ∫ t, (cdf P t-cdf Q t)^2 := by
  have eq : (fun t => (cdf P t-cdf Q t)^2) =
      fun t => disagree P Q t - disagree Q Q t/2 - disagree P P t/2 := by
    ext t
    unfold disagree
    ring
  obtain ⟨a,x⟩ := gapCDF p q
  obtain ⟨b,y⟩ := gapCDF q q
  obtain ⟨c,z⟩ := gapCDF p p
  have d : Integrable (fun t => disagree P Q t-disagree Q Q t/2) := a.sub (b.div_const _)
  rw [eq]
  refine ⟨d.sub (c.div_const _),?_⟩
  rw [integral_sub d (c.div_const _),integral_sub a (b.div_const _),
    integral_div,integral_div,x,y,z]
  unfold risk
  ring

theorem proper (p : Integrable id P) (q : Integrable id Q) :
    risk P P ≤ risk P Q := by
  rw [← sub_nonneg,(excess p q).2]
  exact integral_nonneg fun _ => sq_nonneg _

theorem strict (p : Integrable id P) (q : Integrable id Q) :
    risk P Q = risk P P ↔ P = Q := by
  refine ⟨fun e => ?_,by rintro rfl; rfl⟩
  obtain ⟨i,h⟩ := excess p q
  rw [e,sub_self,eq_comm,integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i] at h
  have ae : ∀ᵐ t, cdf P t = cdf Q t := by
    filter_upwards [h] with t ht
    simpa [sub_eq_zero] using ht
  apply Measure.eq_of_cdf
  ext t
  by_contra ne
  have n : ∀ᶠ x in 𝓝[≥] t, cdf P x ≠ cdf Q x :=
    by
      have a := (((cdf P).right_continuous t).tendsto.sub
        ((cdf Q).right_continuous t).tendsto).eventually_ne (sub_ne_zero.mpr ne)
      simpa [sub_eq_zero] using a
  obtain ⟨b,hb,sub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp n
  obtain ⟨x,hx,hb'⟩ := (Measure.dense_of_ae ae).exists_between (show t < b from hb)
  exact sub (show x ∈ Ico t b from ⟨hb'.1.le,hb'.2⟩) hx

end
end TopicsSampling.Energy
