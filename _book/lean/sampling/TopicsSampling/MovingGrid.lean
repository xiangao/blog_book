module
public import TopicsSampling.Small
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TopicsSampling.Delta
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure T} [IsProbabilityMeasure Q]

/-- Joint independence is unnecessary. Multiply a tight statistic by a
    continuous map with a consistently estimated parameter. -/
theorem smallMap {E W : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [SeminormedAddCommGroup W] [MeasurableSpace W]
    [BorelSpace W] [SecondCountableTopology W]
    {A : ℕ → Ω → E} {Z : T → E} {B : ℕ → Ω → W} {b : W}
    (lim : TendstoInDistribution A atTop Z (fun _ => P) Q)
    (mb : ∀ n, AEMeasurable (B n) P)
    (cb : ∀ᵐ ω ∂P, Tendsto (fun n => B n ω) atTop (𝓝 b))
    {g : E × W → ℝ} (hg : Continuous g) (h0 : ∀ z, g (z,b) = 0) :
    TendstoInMeasure P (fun n ω => g (A n ω,B n ω)) atTop 0 := by
  have j := lim.continuous_comp_prodMk_of_tendstoInMeasure_const hg
    (tendstoInMeasure_of_tendsto_ae (fun n => (mb n).aestronglyMeasurable) cb) mb
  simp_rw [h0] at j
  exact negligible j

theorem gridError {f : ℝ → ℝ} {x d : ℝ} (cf : Continuous f) (df : HasDerivAt f d x)
    {r : ℕ → Ω → ℝ} {Z : T → ℝ}
    (mr : ∀ n, AEMeasurable (r n) P)
    (hr : ∀ᵐ ω ∂P, Tendsto (fun n => r n ω) atTop (𝓝 x))
    (clt : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (r n ω-x))
      atTop Z (fun _ => P) Q) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * (f (r n ω)-f x) -
      d * (Real.sqrt n * (r n ω-x))) atTop 0 := by
  have cont : Continuous (dslope f x) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases e : y = x
    · subst y; exact continuousAt_dslope_same.mpr df.differentiableAt
    · exact (continuousAt_dslope_of_ne e).mpr cf.continuousAt
  have j := smallMap clt mr hr (g := fun p : ℝ × ℝ => p.1 * dslope f x p.2 - d * p.1)
    (by fun_prop) (fun z => by simp [dslope_same,df.deriv,mul_comm])
  simp_rw [mul_assoc (Real.sqrt _) (_ - x) (dslope f x _),
    ← smul_eq_mul,sub_smul_dslope] at j
  exact j

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The random derivative along the fitted segment and the observed
    secant can be replaced together by their population limits. -/
theorem coefficientError {F : ℝ → E → ℝ} {G : ℝ → E → E →L[ℝ] ℝ}
    (der : ∀ x a, HasFDerivAt (F x) (G x a) a) (h : Continuous G.uncurry)
    {b : E} {x : ℝ} {a : ℕ → Ω → E} {r : ℕ → Ω → ℝ} {Z : T → E}
    {H : ℕ → Ω → E →L[ℝ] E} {J : (E →L[ℝ] E)ˣ}
    (ma : ∀ n, AEMeasurable (a n) P) (mr : ∀ n, AEMeasurable (r n) P)
    (mh : ∀ n, AEMeasurable (H n) P)
    (ha : ∀ᵐ ω ∂P, Tendsto (fun n => a n ω) atTop (𝓝 b))
    (hr : ∀ᵐ ω ∂P, Tendsto (fun n => r n ω) atTop (𝓝 x))
    (hh : ∀ᵐ ω ∂P, Tendsto (fun n => H n ω) atTop (𝓝 J.val))
    (clt : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (a n ω-b))
      atTop Z (fun _ => P) Q) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * (F (r n ω) (a n ω)-F (r n ω) b) -
      G x b (J.inv (H n ω (Real.sqrt n • (a n ω-b))))) atTop 0 := by
  let W := fun n ω => ((a n ω,r n ω),H n ω)
  have mw : ∀ n, AEMeasurable (W n) P := fun n => ((ma n).prodMk (mr n)).prodMk (mh n)
  have cw : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 ((b,x),J.val)) := by
    filter_upwards [ha,hr,hh] with ω h₁ h₂ h₃
    exact (h₁.prodMk_nhds h₂).prodMk_nhds h₃
  have s := smooth h b
  have j := smallMap clt mw cw
    (g := fun z : E × ((E × ℝ) × (E →L[ℝ] E)) =>
      segment G b z.2.1.1 z.2.1.2 z.1 - G x b (J.inv (z.2.2 z.1)))
    (((s.comp (continuous_fst.comp continuous_snd)).clm_apply continuous_fst).sub
      ((G x b).continuous.comp (J.inv.continuous.comp
        ((continuous_snd.comp continuous_snd).clm_apply continuous_fst))))
    (fun z => by simp only [atTruth,← mul_apply_eq_comp,J.inv_val,one_apply_eq_self,sub_self])
  simp only [W,map_smul,smul_eq_mul,difference der h] at j ⊢
  exact j

end TopicsSampling.Delta
