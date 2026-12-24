module
public import TopicsSampling.FeasibleWald
public import TopicsSampling.Plug

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Matrix RealInnerProductSpace
open scoped Topology Matrix

namespace TopicsSampling.LinearScore

variable {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ F] {q : ℕ}
set_option maxHeartbeats 1200000

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
/-- Gain applied to the common score vector. W combines the within
    score and the separate between scores for each observed length.
    G is the transformed sample Gram matrix and D selects restrictions. -/
theorem gain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin q)) {G : ℕ → (E →L[ℝ] E)}
    {W : ℕ → (F →L[ℝ] E)} {J : (E →L[ℝ] E)ˣ} {U : F →L[ℝ] E}
    (g : Tendsto G atTop (𝓝 J.val)) (w : Tendsto W atTop (𝓝 U)) :
    Tendsto (fun n => D.comp ((Ring.inverse (G n)).comp (W n))) atTop
      (𝓝 (D.comp (J.inv.comp U))) := by
  have inv := (NormedRing.inverse_continuousAt J).tendsto.comp g
  rw [Ring.inverse_unit] at inv
  have h : Continuous (fun x : (E →L[ℝ] E) × (F →L[ℝ] E) =>
      D.comp (x.1.comp x.2)) := by fun_prop
  exact (h.tendsto _).comp (inv.prodMk_nhds w)

variable {Z : ℕ → Ω → F}
    {W : Fin q → ℕ → Ω → (F →L[ℝ] ℝ)} {U : Fin q → (F →L[ℝ] ℝ)}

noncomputable def estimatedCov (Z : ℕ → Ω → F)
    (W : Fin q → ℕ → Ω → (F →L[ℝ] ℝ)) (n : ℕ) (ω : Ω) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j => (quadratic Z (W i + W j) n ω - quadratic Z (W i) n ω -
    quadratic Z (W j) n ω)/2

omit [IsProbabilityMeasure P] in
theorem estimatedMeas (mz : ∀ n, AEMeasurable (Z n) P)
    (mw : ∀ i n, AEMeasurable (W i n) P) (n : ℕ) :
    AEMeasurable (estimatedCov Z W n) P := by
  exact AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j =>
    (((quadMeas mz (fun r => (mw i r).add (mw j r)) n).sub (quadMeas mz (mw i) n)).sub
      (quadMeas mz (mw j) n)).div_const _

omit [FiniteDimensional ℝ F] [IsProbabilityMeasure P] in
theorem estimatedLimit (ind : iIndepFun Z P) (ident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (mom : MemLp (Z 0) 2 P)
    (w : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n => W i n ω) atTop (𝓝 (U i)))
    (C : Matrix (Fin q) (Fin q) ℝ)
    (factor : ∀ i j, (∫ ω, U i (Z 0 ω) * U j (Z 0 ω) ∂P) = (C*Cᵀ) i j) :
    ∀ᵐ ω ∂P, Tendsto (fun n => estimatedCov Z W n ω) atTop (𝓝 (C*Cᵀ)) := by
  have e (i j : Fin q) : ∀ᵐ ω ∂P, Tendsto (fun n => estimatedCov Z W n ω i j) atTop
      (𝓝 ((C*Cᵀ) i j)) := by
    have s : ∀ᵐ ω ∂P, Tendsto (fun n => (W i + W j) n ω) atTop (𝓝 (U i+U j)) := by
      filter_upwards [w i,w j] with ω a b
      exact a.add b
    filter_upwards [plug ind ident mom s,plug ind ident mom (w i),
      plug ind ident mom (w j)] with ω a b c
    have hi (k) := (mom.continuousLinearMap_comp (U k)).integrable_sq
    have hs := (mom.continuousLinearMap_comp (U i+U j)).integrable_sq
    have l := ((a.sub b).sub c).div_const 2
    have eq : ((∫ ω, ( (U i+U j) (Z 0 ω))^2 ∂P) - (∫ ω, (U i (Z 0 ω))^2 ∂P)
        - (∫ ω, (U j (Z 0 ω))^2 ∂P))/2 = (C*Cᵀ) i j := by
      rw [← factor,← integral_sub hs (hi i),← integral_sub (hs.sub' (hi i)) (hi j),
        ← integral_div]
      apply integral_congr_ae
      filter_upwards with x
      simp only [_root_.add_apply]
      ring
    rw [eq] at l
    exact l
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (e i))] with ω h
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

/-- Fixed and fitted weights can use the same observations. The two
    systems of normal equations must have the displayed representation
    in the same centered stack Y with limiting maps that agree. -/
theorem weightedTest {G T : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G]
    [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {Y : ℕ → Ω → G} {V : T → G}
    (C : Matrix (Fin q) (Fin q) ℝ) (rank : IsUnit C.det)
    (fixed : TendstoInDistribution A atTop
      (fun z : EuclideanSpace ℝ (Fin q) => WithLp.toLp 2 (C *ᵥ z.ofLp))
      (fun _ => P) (stdGaussian _))
    (stack : TendstoInDistribution Y atTop V (fun _ => P) Q)
    (m : ∀ n, AEMeasurable (B n) P)
    {L M : ℕ → Ω → (G →L[ℝ] EuclideanSpace ℝ (Fin q))}
    {N : G →L[ℝ] EuclideanSpace ℝ (Fin q)}
    (ml : ∀ n, AEMeasurable (L n) P) (mm : ∀ n, AEMeasurable (M n) P)
    (lim : ∀ᵐ ω ∂P, Tendsto (fun n => L n ω) atTop (𝓝 N) ∧
       Tendsto (fun n => M n ω) atTop (𝓝 N))
    (eq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, B n ω = L n ω (Y n ω) ∧ A n ω = M n ω (Y n ω))
    (ind : iIndepFun Z P) (ident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (mom : MemLp (Z 0) 2 P) (mw : ∀ i n, AEMeasurable (W i n) P)
    (w : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n => W i n ω) atTop (𝓝 (U i)))
    (factor : ∀ i j, (∫ ω, U i (Z 0 ω) * U j (Z 0 ω) ∂P) = (C*Cᵀ) i j)
    {k : ℕ → Ω → ℝ} (mk : ∀ n, AEMeasurable (k n) P)
    (ck : ∀ᵐ ω ∂P, Tendsto (fun n => k n ω) atTop (𝓝 1)) :
    TendstoInDistribution (fun n ω => (B n ω).ofLp ⬝ᵥ
      (k n ω • estimatedCov Z W n ω)⁻¹ *ᵥ (B n ω).ofLp)
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare q) := by
  have meas (n) : AEMeasurable ((L-M) n) P := (ml n).sub (mm n)
  have small : TendstoInMeasure P (L-M) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (meas n).aestronglyMeasurable)
    filter_upwards [lim] with ω h
    simpa only [Pi.sub_apply,sub_self] using h.1.sub h.2
  refine feasible C rank (perturb fixed stack m meas small ?_)
    (estimatedMeas (fun i => (ident i).aemeasurable_fst) mw)
    (estimatedLimit ind ident mom w C factor) mk ck
  filter_upwards [eq] with ω h
  filter_upwards [h] with n hn
  rw [hn.1,hn.2]
  rfl

end TopicsSampling.LinearScore
