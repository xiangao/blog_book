module
public import TopicsSampling.Design
public import TopicsSampling.PopulationGrid

@[expose] public section
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.Logit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At any second covariate y the affine index in x is B + x U,
    where B picks out the intercept plus y times the second main effect
    and U the first main effect plus y times the interaction. -/
noncomputable def line (B U : E →L[ℝ] ℝ) (x : ℝ) := B + x • U

noncomputable def change (B U C W : E →L[ℝ] ℝ) (x : ℝ) :=
  slope (line B U) U x - slope (line C W) W x

noncomputable def direction (B U C W : E →L[ℝ] ℝ) (x : ℝ) (b : E) :=
  gradient (line B U) U x b - gradient (line C W) W x b

noncomputable def shift (B U C W : E →L[ℝ] ℝ) (x : ℝ) (b : E) :=
  curve (B b + x * U b) * (U b)^2 - curve (C b + x * W b) * (W b)^2

theorem dGrid (B U C W : E →L[ℝ] ℝ) (x : ℝ) (b : E) :
    HasDerivAt (fun r => change B U C W r b) (shift B U C W x b) x :=
  (gridDerivative (B b) (U b) x).sub (gridDerivative (C b) (W b) x)

theorem dCoef (B U C W : E →L[ℝ] ℝ) (x : ℝ) (b : E) :
    HasFDerivAt (change B U C W x) (direction B U C W x b) b :=
  (slopeDerivative (line B U) U x b).sub (slopeDerivative (line C W) W x b)

theorem directionContinuous (B U C W : E →L[ℝ] ℝ) :
    Continuous (direction B U C W).uncurry :=
  (smoothGradient (J := line B U) (by unfold line; fun_prop) U).sub
    (smoothGradient (J := line C W) (by unfold line; fun_prop) W)

theorem changeContinuous (B U C W : E →L[ℝ] ℝ) :
    Continuous (change B U C W).uncurry := by
  have hc := densityContinuous
  change Continuous (fun p : ℝ × E =>
    density (B p.2 + p.1 * U p.2) * U p.2 - density (C p.2 + p.1 * W p.2) * W p.2)
  fun_prop

/-- Chapter 2. Two targets of the same fitted contrast, first the
    sample grid (studentized), then the population grid (unscaled variance).
    Choosing W = 0 gives a single slope. -/
theorem endpoints {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι × ℝ} {a : ℕ → Ω → EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι}
    {J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ} {S : Matrix ι ι ℝ}
    (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (model : Binary P (X 0) b) (thirdMom : MemLp (fun ω => (X 0 ω).1) 3 P)
    (pop : ∫ ω, secant (X 0 ω) b b ∂P = J.val)
    (psd : S.PosSemidef) (rep : ∀ t : EuclideanSpace ℝ ι, t ⬝ᵥ S *ᵥ t = ⟪t,J.val t⟫)
    (fit : ∀ᵐ ω ∂P, solves (fun i => X i ω) (fun n => a n ω))
    (ma : ∀ n, AEMeasurable (a n) P)
    (B U C W r : EuclideanSpace ℝ ι →L[ℝ] ℝ) {x : ℝ} (hx : ∫ ω, r (X 0 ω).1 ∂P = x)
    (pos : 0 < quad J.inv (direction B U C W x b)) :
    let R := Ratio.avg X (fun z => r z.1)
    let F := change B U C W
    let G := direction B U C W
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (F (R n ω) (a n ω) - F (R n ω) b) /
        Real.sqrt (quad (invInfo X a n ω) (G (R n ω) (a n ω))))
        atTop id (fun _ => P) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (F (R n ω) (a n ω) - F x b))
      atTop id (fun _ => P) (gaussianReal 0
        (quad J.inv (G x b) + (shift B U C W x b)^2 *
          Var[fun ω => r (X 0 ω).1; P]).toNNReal) := by
  have reg := regularOfDesign ind idn model thirdMom pop
  have mx : MemLp (fun ω => (X 0 ω).1) 2 P := thirdMom.mono_exponent (by norm_num)
  have moment := mx.continuousLinearMap_comp r
  have mr : Measurable (fun z : EuclideanSpace ℝ ι × ℝ => r z.1) := r.continuous.measurable.comp measurable_fst
  have hr := Ratio.average ind idn mr (moment.integrable (by norm_num))
  rw [hx] at hr
  exact ⟨fittedWald reg model fit ma psd rep (dCoef B U C W) (directionContinuous B U C W)
      (Ratio.avgMeas idn mr) hr pos,
    populationGrid reg model fit ma psd rep (dCoef B U C W) (directionContinuous B U C W)
      (changeContinuous B U C W) r.continuous.measurable moment hx (dGrid B U C W x b)⟩

end TopicsSampling.Logit
