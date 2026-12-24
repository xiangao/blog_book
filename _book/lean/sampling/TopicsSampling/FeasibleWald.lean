module
public import TopicsSampling.JointWald

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Matrix RealInnerProductSpace
open scoped Topology Matrix

namespace TopicsSampling.LinearScore

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Row (EuclideanSpace ℝ ι)}
    {J : ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι))ˣ}
    {b : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {q : ℕ}
set_option maxHeartbeats 1200000

/-- Replacing the fixed-weight estimator preserves the restriction limit
    when their scaled difference is a vanishing linear map of a tight
    finite stack of scores. No independence of weights is needed. -/
theorem perturb {E F T U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace T] [MeasurableSpace U]
    {Q : Measure T} {R : Measure U} [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {A B : ℕ → Ω → E} {Y : ℕ → Ω → F} {Z : T → E} {V : U → F}
    (fixed : TendstoInDistribution A atTop Z (fun _ => P) Q)
    (stack : TendstoInDistribution Y atTop V (fun _ => P) R)
    (m : ∀ n, AEMeasurable (B n) P)
    {L : ℕ → Ω → (F →L[ℝ] E)} (ml : ∀ n, AEMeasurable (L n) P)
    (lim : TendstoInMeasure P L atTop (fun _ => 0))
    (eq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, B n ω - A n ω = L n ω (Y n ω)) :
    TendstoInDistribution B atTop Z (fun _ => P) Q := by
  have h := stack.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : F × (F →L[ℝ] E) => p.2 p.1) (by fun_prop) lim ml
  have sub := Ratio.transfer h (fun n => (m n).sub (fixed.forall_aemeasurable n)) eq
  apply tendstoInDistribution_of_tendstoInMeasure_sub B Z fixed _ m
  rw [tendstoInMeasure_iff_norm]
  intro ε pos
  let G := {x : E | ε ≤ ‖x‖}
  have closed : IsClosed G := isClosed_le continuous_const continuous_norm
  have zero : R.map (fun _ => (0:E)) G = 0 := by
    rw [Measure.map_apply measurable_const closed.measurableSet]
    simp [G,pos.not_ge]
  have boundary := measure_mono_null (show frontier G ⊆ G by
    simpa [closed.closure_eq] using frontier_subset_closure (s := G)) zero
  have l := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' sub.tendsto boundary
  change Tendsto (fun n => P.map (B n-A n) G) atTop (𝓝 (R.map (fun _ => (0:E)) G)) at l
  rw [zero] at l
  apply l.congr'
  exact Eventually.of_forall fun n => by
    simp only [Pi.zero_apply,sub_zero]
    exact Measure.map_apply_of_aemeasurable (sub.forall_aemeasurable n) closed.measurableSet

/-- We allow a data-dependent covariance rule, including fitted weights. -/
theorem feasible {A : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    (C : Matrix (Fin q) (Fin q) ℝ) (rank : IsUnit C.det)
    (clt : TendstoInDistribution A atTop
      (fun z : EuclideanSpace ℝ (Fin q) => WithLp.toLp 2 (C *ᵥ z.ofLp))
      (fun _ => P) (stdGaussian _))
    {H : ℕ → Ω → Matrix (Fin q) (Fin q) ℝ}
    (mh : ∀ n, AEMeasurable (H n) P)
    (ch : ∀ᵐ ω ∂P, Tendsto (fun n => H n ω) atTop (𝓝 (C*Cᵀ)))
    {k : ℕ → Ω → ℝ}
    (mk : ∀ n, AEMeasurable (k n) P)
    (ck : ∀ᵐ ω ∂P, Tendsto (fun n => k n ω) atTop (𝓝 1)) :
    TendstoInDistribution (fun n ω => (A n ω).ofLp ⬝ᵥ
      (k n ω • H n ω)⁻¹ *ᵥ (A n ω).ofLp)
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare q) := by
  let B : ℕ → Ω → Fin q → Fin q → ℝ := fun n ω i j => ((k n ω • H n ω : Matrix (Fin q) (Fin q) ℝ)⁻¹) i j
  have m (n) : AEMeasurable (B n) P :=
    inversion.comp_aemeasurable ((mk n).smul (mh n))
  have h : TendstoInMeasure P B atTop (fun _ i j => ((C*Cᵀ)⁻¹) i j) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (m n).aestronglyMeasurable)
    filter_upwards [ck,ch] with ω a v
    have l := a.smul v
    rw [one_smul] at l
    have u : ContinuousAt Ring.inverse (C*Cᵀ).det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      apply continuousAt_inv₀
      rw [det_mul,det_transpose]
      exact (rank.mul rank).ne_zero
    exact (continuousAt_matrix_inv (C*Cᵀ) u).tendsto.comp l
  have lim := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun t : EuclideanSpace ℝ (Fin q) × (Fin q → Fin q → ℝ) =>
      ∑ i, t.1 i * ∑ j, t.2 i j * t.1 j) (by fun_prop) h m
  exact Ratio.changeLaw lim (gaussianQuadratic C rank)

end TopicsSampling.LinearScore
