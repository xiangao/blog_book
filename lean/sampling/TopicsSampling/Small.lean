module
public import TopicsSampling.Delta
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TopicsSampling.Delta
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure T} [IsProbabilityMeasure Q]

/-- Weak convergence to the point mass at zero gives a negligible remainder. -/
theorem negligible {A : ℕ → Ω → ℝ}
    (lim : TendstoInDistribution A atTop (fun _ : T => (0:ℝ)) (fun _ => P) Q) :
    TendstoInMeasure P A atTop 0 := by
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  let F := {x : ℝ | ε ≤ ‖x‖}
  have c : IsClosed F := isClosed_le continuous_const continuous_norm
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim.tendsto c
  change limsup (fun i => (P.map (A i)) F) atTop ≤ (Q.map (fun _ => (0:ℝ))) F at h
  rw [Measure.map_apply measurable_const c.measurableSet] at h
  have empty : (fun _ : T => (0:ℝ)) ⁻¹' F = ∅ := by ext; simp [F,hε.not_ge]
  rw [empty,measure_empty] at h
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt hδ)] with n hn
  rw [Measure.map_apply_of_aemeasurable (lim.forall_aemeasurable n) c.measurableSet] at hn
  simpa [F,Set.preimage] using hn.le

theorem addSmall {A B : ℕ → Ω → ℝ} (ma : ∀ n, AEMeasurable (A n) P)
    (mb : ∀ n, AEMeasurable (B n) P) (ha : TendstoInMeasure P A atTop 0)
    (hb : TendstoInMeasure P B atTop 0) : TendstoInMeasure P (A+B) atTop 0 := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((ma n).add (mb n)).aestronglyMeasurable)).2
  intro s hs
  obtain ⟨u,hu,h₁⟩ := (ha.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨v,hv,h₂⟩ := (hb.comp (hs.comp hu).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨u ∘ v,hu.comp hv,?_⟩
  filter_upwards [h₁,h₂] with ω h k
  simpa [Function.comp_def] using (h.comp hv.tendsto_atTop).add k

end TopicsSampling.Delta
