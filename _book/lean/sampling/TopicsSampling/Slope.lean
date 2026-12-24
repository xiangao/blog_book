module
public import TopicsSampling.LogitBase

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TopicsSampling.Logit
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For the interaction model at a given y, J x evaluates the index with
    row (1,x,y,xy) and U evaluates the slope with row (0,1,0,y). -/
noncomputable def slope (J : ℝ → E →L[ℝ] ℝ) (U : E →L[ℝ] ℝ) (x : ℝ) (b : E) :=
  density (J x b) * U b

noncomputable def gradient (J : ℝ → E →L[ℝ] ℝ) (U : E →L[ℝ] ℝ) (x : ℝ) (b : E) :=
  density (J x b) • U + U b • (curve (J x b) • J x)

theorem slopeDerivative (J : ℝ → E →L[ℝ] ℝ) (U : E →L[ℝ] ℝ) (x : ℝ) (b : E) :
    HasFDerivAt (slope J U x) (gradient J U x b) b :=
  ((densityDerivative (J x b)).comp_hasFDerivAt b (J x).hasFDerivAt).mul U.hasFDerivAt

theorem smoothGradient {J : ℝ → E →L[ℝ] ℝ} (h : Continuous J) (U : E →L[ℝ] ℝ) :
    Continuous (gradient J U).uncurry := by
  have hp : Continuous prob := continuous_iff_continuousAt.mpr
    fun z => (probabilityDerivative z).continuousAt
  have hd : Continuous density := continuous_iff_continuousAt.mpr
    fun z => (densityDerivative z).continuousAt
  unfold Function.uncurry gradient curve
  fun_prop

/-- The derivative in the evaluation point, needed when the target
    itself is defined at the population mean of the first covariate. -/
theorem gridDerivative (b u x : ℝ) :
    HasDerivAt (fun r => density (b+r*u)*u) (curve (b+x*u)*u^2) x := by
  have g : HasDerivAt (fun r => b+r*u) u x := by
    simpa using ((hasDerivAt_id' x).mul_const u).const_add b
  convert ((densityDerivative _).comp x g).mul_const u using 1
  · rfl
  · ring

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure T} [IsProbabilityMeasure Q]
  {D : Type*} [MeasurableSpace D] [TopologicalSpace D] [BorelSpace D]

/-- Conditional on a coefficient CLT and consistent covariance estimate,
    a slope contrast uses the difference of derivatives in one Wald statistic.
    Set the lower endpoint slope functional to zero for a single slope. -/
theorem contrastWald {J K : ℝ → E →L[ℝ] ℝ} (j : Continuous J) (k : Continuous K)
    (U V : E →L[ℝ] ℝ) {b : E} {x : ℝ} {a : ℕ → Ω → E} {r : ℕ → Ω → ℝ} {Z : T → E}
    (ma : ∀ n, AEMeasurable (a n) P) (mr : ∀ n, AEMeasurable (r n) P)
    (ha : ∀ᵐ ω ∂P, Tendsto (fun n => a n ω) atTop (𝓝 b))
    (hr : ∀ᵐ ω ∂P, Tendsto (fun n => r n ω) atTop (𝓝 x))
    (clt : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (a n ω - b))
      atTop Z (fun _ => P) Q)
    {C : ℕ → Ω → D} {M : D} (W : D → (E →L[ℝ] ℝ) → ℝ) (hw : Continuous W.uncurry)
    (mc : ∀ n, AEMeasurable (C n) P)
    (hc : ∀ᵐ ω ∂P, Tendsto (fun n => C n ω) atTop (𝓝 M))
    (law : HasLaw (fun z => (gradient J U x b - gradient K V x b) (Z z))
      (gaussianReal 0 (W M (gradient J U x b - gradient K V x b)).toNNReal) Q)
    (pos : 0 < W M (gradient J U x b - gradient K V x b)) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      ((slope J U (r n ω) (a n ω) - slope K V (r n ω) (a n ω)) -
       (slope J U (r n ω) b - slope K V (r n ω) b)) /
      Real.sqrt (W (C n ω) (gradient J U (r n ω) (a n ω) - gradient K V (r n ω) (a n ω))))
      atTop id (fun _ => P) (gaussianReal 0 1) :=
  Delta.wald (F := fun x => slope J U x - slope K V x)
    (G := fun x b => gradient J U x b - gradient K V x b)
    (fun x b => (slopeDerivative J U x b).sub (slopeDerivative K V x b))
    ((smoothGradient j U).sub (smoothGradient k V))
    ma mr ha hr clt W hw mc hc law pos

end TopicsSampling.Logit
