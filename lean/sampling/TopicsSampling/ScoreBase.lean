module
-- Reused from EconometricsLean/score-clt/ScoreCLT.lean lines 24–64.
-- SHA-256 af445f018ee74a04aad6b0cf12277061721e917517851a672bc0b15e2014a129
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

public section
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology

namespace EconometricsGuide.ScoreCLT
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P]

set_option maxHeartbeats 1000000

/-- Chapter 2. The score of a finite-dimensional model has a Gaussian limit
under iid sampling, square integrability and centering. S specifies the covariance
by its quadratic form, including singular S. -/
theorem iidScore (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (hx : MemLp (X 0) 2 P) (centered : ∫ ω, X 0 ω ∂P = 0)
    (indep : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (S : Matrix ι ι ℝ) (psd : S.PosSemidef)
    (covar : ∀ t : EuclideanSpace ℝ ι, Var[fun ω => ⟪X 0 ω,t⟫; P] = t ⬝ᵥ S *ᵥ t) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω)
      atTop id (fun _ => P) (multivariateGaussian 0 S) := by
  let G := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have mX (i : ℕ) := (ident i).aemeasurable_fst
  apply TendstoInDistribution.of_inner aemeasurable_id (by fun_prop)
  intro t
  have test : Measurable (fun z : EuclideanSpace ℝ ι => ⟪z,t⟫) := by fun_prop
  have m : ∫ ω, ⟪X 0 ω,t⟫ ∂P = 0 := by
    calc
      _ = ∫ ω, (innerSL ℝ t) (X 0 ω) ∂P := integral_congr_ae (Filter.Eventually.of_forall fun ω => real_inner_comm _ _)
      _ = (innerSL ℝ t) (∫ ω, X 0 ω ∂P) := (innerSL ℝ t).integral_comp_comm (hx.integrable (by norm_num))
      _ = 0 := by rw [centered, map_zero]
  have gaussian : HasLaw (fun z : EuclideanSpace ℝ ι => ⟪z,t⟫)
      (gaussianReal 0 (Var[fun ω => ⟪X 0 ω,t⟫; P]).toNNReal) G := by
    refine ⟨test.aemeasurable, ?_⟩
    have law := IsGaussian.map_eq_gaussianReal (μ := G) (innerSL ℝ t)
    have mean : ∫ z, (innerSL ℝ t) z ∂G = 0 := by
      rw [(innerSL ℝ t).integral_comp_id_comm IsGaussian.integrable_id]
      simp [G]
    have v : Var[⇑(innerSL ℝ t); G] = t ⬝ᵥ S *ᵥ t := by
      change Var[fun z => ⟪t,z⟫; G] = _
      rw [← covariance_self, ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian psd]
      · exact IsGaussian.memLp_two_id
      · fun_prop
    rw [mean, v] at law
    rw [covar]
    convert law using 2
    exact funext fun z => real_inner_comm t z
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ω => ⟪X i ω,t⟫) gaussian (hx.inner_const t)
    (indep.comp (fun _ z => ⟪z,t⟫) (fun _ => test))
    (fun i => (ident i).comp test)
  simpa only [id_eq, real_inner_smul_left, sum_inner, m, mul_zero, sub_zero] using h

end EconometricsGuide.ScoreCLT
