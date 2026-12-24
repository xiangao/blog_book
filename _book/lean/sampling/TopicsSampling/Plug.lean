module
public import TopicsSampling.Sandwich

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TopicsSampling.LinearScore

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → E}
    {V : ℕ → Ω → (E →L[ℝ] ℝ)} {W : E →L[ℝ] ℝ}

noncomputable def quadratic (Z : ℕ → Ω → E) (V : ℕ → Ω → (E →L[ℝ] ℝ)) (n : ℕ) (ω : Ω) :=
  Ratio.avg Z (fun z => (V n ω z)^2) n ω

omit [IsProbabilityMeasure P] in
theorem quadMeas (mz : ∀ i, AEMeasurable (Z i) P) (mv : ∀ i, AEMeasurable (V i) P) (n : ℕ) :
    AEMeasurable (quadratic Z V n) P := by
  have c : Continuous (fun t : E × (E →L[ℝ] ℝ) => (t.2 t.1)^2) := by fun_prop
  apply AEMeasurable.div_const
  apply Finset.aemeasurable_fun_sum
  exact fun i _ => c.measurable.comp_aemeasurable ((mz i).prodMk (mv n))

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure P] in
theorem plug (ind : iIndepFun Z P) (ident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (moment : MemLp (Z 0) 2 P) (lim : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 W)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => quadratic Z V n ω) atTop (𝓝 (∫ ω, (W (Z 0 ω))^2 ∂P)) := by
  have e := Ratio.average ind ident (f := fun z => ‖z‖^2) (by fun_prop) moment.norm.integrable_sq
  have p := Ratio.average ind ident (f := fun z => (W z)^2) (by fun_prop)
    (moment.continuousLinearMap_comp W).integrable_sq
  filter_upwards [e,p,lim] with ω he hp hl
  have g := (hl.sub_const W).norm
  rw [sub_self,norm_zero] at g
  have h := (g.mul (g.add_const (2*‖W‖))).mul he
  rw [zero_mul,zero_mul] at h
  have l : Tendsto (fun n => quadratic Z V n ω - Ratio.avg Z (fun z => (W z)^2) n ω)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm _ h
    intro n
    simpa [meat,Ratio.avg,quadratic,gap,size,score] using
      meanBound (fun i t => (Z i t,0)) (V n ω) W 0 0 n ω
  simpa only [sub_add_cancel,zero_add] using l.add hp

end TopicsSampling.LinearScore
