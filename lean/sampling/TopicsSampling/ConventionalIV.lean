module
public import TopicsSampling.Plug
public import TopicsSampling.ClusterTest

@[expose] public section
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology
namespace TopicsSampling.LinearScore

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Observation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ × (E →L[ℝ] ℝ)

noncomputable def residual (b : E) : Observation E →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _ -
    ((ContinuousLinearMap.apply ℝ ℝ) b).comp (ContinuousLinearMap.snd ℝ ℝ _)

theorem residualContinuous : Continuous (residual (E := E)) := by
  exact continuous_const.sub
    ((ContinuousLinearMap.apply ℝ ℝ (E' := E)).continuous.clm_comp continuous_const)

noncomputable def iv (Z : ℕ → Ω → E) (Y : ℕ → Ω → Observation E) (i : ℕ) (ω : Ω) :
    Row E := ((Y i ω).1 • Z i ω, (Y i ω).2.smulRight (Z i ω))

theorem product (b : E) (z : E) (y : Observation E) (W : E →L[ℝ] ℝ) :
    (W (score b (y.1 • z,y.2.smulRight z)))^2 = (residual b y)^2 * (W z)^2 := by
  change (W (y.1 • z - y.2 b • z))^2 = (y.1 - y.2 b)^2 * (W z)^2
  rw [← sub_smul,map_smul,smul_eq_mul,mul_pow]

/-- The textbook just-identified variance scaled by sample size. Use
    the actual regressors in the residuals and the instruments in the
    second moment. -/
noncomputable def conventional (D : E →L[ℝ] ℝ) (Z : ℕ → Ω → E)
    (Y : ℕ → Ω → Observation E) (n : ℕ) (ω : Ω) :=
  quadratic Y (fun i v => residual (fit (iv Z Y) i v)) n ω *
    quadratic Z (weight D (iv Z Y)) n ω

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Z : ℕ → Ω → E} {Y : ℕ → Ω → Observation E} {J : (E →L[ℝ] E)ˣ} {b : E}

structure Conditions (P : Measure Ω) (Z : ℕ → Ω → E) (Y : ℕ → Ω → Observation E)
    (b : E) (J : (E →L[ℝ] E)ˣ) : Prop where
  reg : Regular P (iv Z Y) b J
  zi : iIndepFun Z P
  yi : iIndepFun Y P
  zd : ∀ i, IdentDistrib (Z i) (Z 0) P P
  yd : ∀ i, IdentDistrib (Y i) (Y 0) P P
  zm : MemLp (Z 0) 2 P
  ym : MemLp (Y 0) 2 P
  hom : ∀ W : E →L[ℝ] ℝ,
    (∫ ω, (residual b (Y 0 ω))^2 * (W (Z 0 ω))^2 ∂P) =
      (∫ ω, (residual b (Y 0 ω))^2 ∂P) * (∫ ω, (W (Z 0 ω))^2 ∂P)

omit [IsProbabilityMeasure P] in
theorem conventionalMeas (h : Conditions P Z Y b J) (D : E →L[ℝ] ℝ) (n : ℕ) :
    AEMeasurable (conventional D Z Y n) P :=
  (quadMeas (fun i => (h.yd i).aemeasurable_fst)
    (fun i => residualContinuous.measurable.comp_aemeasurable (fitMeas h.reg i)) n).mul
      (quadMeas (fun i => (h.zd i).aemeasurable_fst) (weightMeas h.reg D) n)

theorem conventionalLimit (h : Conditions P Z Y b J) (D : E →L[ℝ] ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => conventional D Z Y n ω) atTop
      (𝓝 (∫ ω, (D.comp J.inv (score b (iv Z Y 0 ω)))^2 ∂P)) := by
  have l := limits h.reg D
  have r := plug h.yi h.yd h.ym (V := fun i ω => residual (fit (iv Z Y) i ω))
    (W := residual b) (l.mono fun _ e => (residualContinuous.tendsto b).comp e.2.1)
  have z := plug h.zi h.zd h.zm (V := weight D (iv Z Y)) (W := D.comp J.inv)
    (l.mono fun _ e => e.2.2)
  simp only [iv,product,h.hom]
  filter_upwards [r,z] with ω hr hz
  exact hr.mul hz

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ℕ → Ω → EuclideanSpace ℝ ι} {T : ℕ → Ω → Observation (EuclideanSpace ℝ ι)}
    {M : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ} {c : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ}

/-- Conventional one-restriction IV test under a common second moment
    and fixed, nonsingular population cross moment. -/
theorem conventionalWald (h : Conditions P U T c M) (psd : S.PosSemidef)
    (cov : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪score c (iv U T 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (D : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (pos : 0 < ∫ ω, (D.comp M.inv (score c (iv U T 0 ω)))^2 ∂P) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n * (D (fit (iv U T) n ω) - D c) /
      Real.sqrt (conventional D U T n ω))^2)
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare 1) := by
  have l := Ratio.student (contrast h.reg psd cov D) (projection h.reg psd cov (D.comp M.inv))
    (conventionalMeas h D) (conventionalLimit h D) pos
  exact Ratio.changeLaw (l.continuous_comp (g := fun z => z^2) (by fun_prop)) squareLaw

end
end TopicsSampling.LinearScore
