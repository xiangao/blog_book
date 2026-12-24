module
public import TopicsSampling.Student
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TopicsSampling.Delta
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def segment (G : ℝ → E → E →L[ℝ] ℝ) (b a : E) (x : ℝ) :=
  ∫ t in (0:ℝ)..1, G x (b + t • (a-b))

theorem smooth {G : ℝ → E → E →L[ℝ] ℝ}
    (h : Continuous G.uncurry) (b : E) :
    Continuous (fun z : E × ℝ => segment G b z.1 z.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact h.comp (show Continuous (fun p : (E × ℝ) × ℝ =>
      (p.1.2,b + p.2 • (p.1.1-b))) by fun_prop)

theorem atTruth (G : ℝ → E → E →L[ℝ] ℝ) (b : E) (x : ℝ) :
    segment G b b x = G x b := by
  simp [segment]

/-- Integrate with the grid value held fixed on each coefficient path. -/
theorem difference {F : ℝ → E → ℝ} {G : ℝ → E → E →L[ℝ] ℝ}
    (der : ∀ x a, HasFDerivAt (F x) (G x a) a) (h : Continuous G.uncurry)
    (b a : E) (x : ℝ) : segment G b a x (a-b) = F x a - F x b := by
  have line (t : ℝ) : HasDerivAt (fun s : ℝ => b + s • (a-b)) (a-b) t := by
    simpa using ((hasDerivAt_id t).smul_const (a-b)).const_add b
  have path (t : ℝ) (_ : t ∈ Set.uIcc (0:ℝ) 1) :=
    (der x (b + t • (a-b))).comp_hasDerivAt t (line t)
  have c : Continuous (fun t : ℝ => G x (b + t • (a-b))) :=
    h.comp (show Continuous (fun t : ℝ => (x,b + t • (a-b))) by fun_prop)
  unfold segment
  rw [ContinuousLinearMap.intervalIntegral_apply (c.intervalIntegrable 0 1)]
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt path
    ((c.clm_apply continuous_const).intervalIntegrable 0 1)
  simpa [Function.comp_def,add_comm b] using ft

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure T} [IsProbabilityMeasure Q]

/-- Delta method for an estimated evaluation point. Both the estimate
    and its target use the same point, which may depend on the sample. -/
theorem delta {F : ℝ → E → ℝ} {G : ℝ → E → E →L[ℝ] ℝ}
    (der : ∀ x a, HasFDerivAt (F x) (G x a) a) (h : Continuous G.uncurry)
    {b : E} {x : ℝ} {a : ℕ → Ω → E} {r : ℕ → Ω → ℝ} {Z : T → E}
    (ma : ∀ n, AEMeasurable (a n) P) (mr : ∀ n, AEMeasurable (r n) P)
    (ha : ∀ᵐ ω ∂P, Tendsto (fun n => a n ω) atTop (𝓝 b))
    (hr : ∀ᵐ ω ∂P, Tendsto (fun n => r n ω) atTop (𝓝 x))
    (clt : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (a n ω - b))
      atTop Z (fun _ => P) Q) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (F (r n ω) (a n ω) - F (r n ω) b))
      atTop (fun z => G x b (Z z)) (fun _ => P) Q := by
  let W := fun n ω => (a n ω,r n ω)
  have hw : ∀ n, AEMeasurable (W n) P := fun n => (ma n).prodMk (mr n)
  have cw : TendstoInMeasure P W atTop (fun _ => (b,x)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hw n).aestronglyMeasurable)
    filter_upwards [ha,hr] with ω ha' hr'
    exact ha'.prodMk_nhds hr'
  have j := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : E × (E × ℝ) => segment G b z.2.1 z.2.2 z.1)
    (((smooth h b).comp continuous_snd).clm_apply continuous_fst) cw hw
  simp only [W, map_smul, smul_eq_mul, difference der h, atTruth] at j
  exact j

variable {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
  [BorelSpace D]

/-- W contracts a covariance estimate with the estimated derivative.
    The limiting variance must be positive for a Wald statistic. -/
theorem wald {F : ℝ → E → ℝ} {G : ℝ → E → E →L[ℝ] ℝ}
    (der : ∀ x a, HasFDerivAt (F x) (G x a) a) (h : Continuous G.uncurry)
    {b : E} {x : ℝ} {a : ℕ → Ω → E} {r : ℕ → Ω → ℝ} {Z : T → E}
    (ma : ∀ n, AEMeasurable (a n) P) (mr : ∀ n, AEMeasurable (r n) P)
    (ha : ∀ᵐ ω ∂P, Tendsto (fun n => a n ω) atTop (𝓝 b))
    (hr : ∀ᵐ ω ∂P, Tendsto (fun n => r n ω) atTop (𝓝 x))
    (clt : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (a n ω - b))
      atTop Z (fun _ => P) Q)
    {C : ℕ → Ω → D} {V : D} (W : D → (E →L[ℝ] ℝ) → ℝ) (hw : Continuous W.uncurry)
    (mc : ∀ n, AEMeasurable (C n) P)
    (hc : ∀ᵐ ω ∂P, Tendsto (fun n => C n ω) atTop (𝓝 V))
    (law : HasLaw (fun z => G x b (Z z)) (gaussianReal 0 (W V (G x b)).toNNReal) Q)
    (pos : 0 < W V (G x b)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (F (r n ω) (a n ω) - F (r n ω) b) / Real.sqrt (W (C n ω) (G (r n ω) (a n ω))))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have c : Continuous (fun z : D × (ℝ × E) => W z.1 (G z.2.1 z.2.2)) :=
    hw.comp (continuous_fst.prodMk (h.comp continuous_snd))
  refine Ratio.student (V := fun n ω => W (C n ω) (G (r n ω) (a n ω)))
    (delta der h ma mr ha hr clt) law ?_ ?_ pos
  · exact fun n => c.measurable.comp_aemeasurable
      ((mc n).prodMk ((mr n).prodMk (ma n)))
  · filter_upwards [ha,hr,hc] with ω ha' hr' hc'
    exact (c.tendsto _).comp (hc'.prodMk_nhds (hr'.prodMk_nhds ha'))

end TopicsSampling.Delta
