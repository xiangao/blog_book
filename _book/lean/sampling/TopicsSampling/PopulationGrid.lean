module
public import TopicsSampling.GridVariance

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.Logit

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem combinedAvg (J : (E →L[ℝ] E)ˣ) (D : E →L[ℝ] ℝ) (b : E) (r : E → ℝ)
    (d : ℝ) (X : ℕ → Ω → E × ℝ) (n : ℕ) (ω : Ω) (a : E)
    (root : gradientAvg (fun i => X i ω) n a = 0) :
    Ratio.avg X (combined J D b r d) n ω =
      D (J.inv (curvatureAvg (fun i => X i ω) n b a (a-b))) +
        d * Ratio.avg X (fun z => r z.1) n ω := by
  rw [sampleExpand,root,zero_sub]
  simp only [Ratio.avg,gradientAvg,combined,sum_add_distrib,sum_neg_distrib,map_sum,
    ← mul_sum,influenceMap,ContinuousLinearMap.comp_apply,neg_apply,map_neg,map_smul,smul_eq_mul]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → EuclideanSpace ℝ ι × ℝ} {a : ℕ → Ω → EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι}
  {J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ} {S : Matrix ι ι ℝ}

set_option maxHeartbeats 800000 in
/-- Population-mean target. Unlike the test at the observed grid, its
    Gaussian limit contains the contribution of the estimated mean. -/
theorem populationGrid (reg : Regular P X b J) (model : Binary P (X 0) b)
    (fit : ∀ᵐ ω ∂P, solves (fun i => X i ω) (fun n => a n ω))
    (ma : ∀ n, AEMeasurable (a n) P)
    (psd : S.PosSemidef) (rep : ∀ t : EuclideanSpace ℝ ι, t ⬝ᵥ S *ᵥ t = ⟪t,J.val t⟫)
    {F : ℝ → EuclideanSpace ℝ ι → ℝ} {G : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ}
    (der : ∀ x c, HasFDerivAt (F x) (G x c) c) (h : Continuous G.uncurry)
    (cf : Continuous F.uncurry)
    {r : EuclideanSpace ℝ ι → ℝ} (mr : Measurable r) (mom : MemLp (fun ω => r (X 0 ω).1) 2 P)
    {x d : ℝ} (hx : ∫ ω, r (X 0 ω).1 ∂P = x)
    (df : HasDerivAt (fun u => F u b) d x) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (F (Ratio.avg X (fun z => r z.1) n ω) (a n ω) - F x b))
      atTop id (fun _ => P) (gaussianReal 0
        (quad J.inv (G x b) + d^2 * Var[fun ω => r (X 0 ω).1; P]).toNNReal) := by
  let Y := fun z : EuclideanSpace ℝ ι × ℝ => r z.1
  let R := Ratio.avg X Y
  let D := G x b
  let H := curv X (fun _ _ => b) a
  have mY : Measurable Y := mr.comp measurable_fst
  have mR : ∀ n, AEMeasurable (R n) P := Ratio.avgMeas reg.identical mY
  have hR := Ratio.average reg.independent reg.identical mY (mom.integrable (by norm_num))
  have cR := meanLimit reg.independent reg.identical mY mom
  have hx' : ∫ ω, Y (X 0 ω) ∂P = x := hx
  rw [hx'] at hR cR
  have c := coefficients reg fit ma psd fun t => (information reg model t).trans (rep t).symm
  have fl := fitLaw reg fit
  have mH : ∀ n, AEMeasurable (H n) P :=
    curvMeas reg.identical (fun _ => aemeasurable_const) ma
  let A := fun (n : ℕ) ω => Real.sqrt n * (F (R n ω) (a n ω)-F (R n ω) b) -
    D (J.inv (H n ω (Real.sqrt n • (a n ω-b))))
  let B := fun (n : ℕ) ω => Real.sqrt n * (F (R n ω) b-F x b) -
    d * (Real.sqrt n * (R n ω-x))
  have hA : TendstoInMeasure P A atTop 0 :=
    Delta.coefficientError (J := J) der h ma mR mH
      (fl.mono fun _ e => e.2.1) hR (fl.mono fun _ e => e.2.2.1) c
  have hB : TendstoInMeasure P B atTop 0 :=
    Delta.gridError (cf.comp (continuous_id.prodMk continuous_const)) df mR hR cR
  have mF (n) : AEMeasurable (fun ω => F (R n ω) (a n ω)) P :=
    cf.measurable.comp_aemeasurable ((mR n).prodMk (ma n))
  have mFb (n) : AEMeasurable (fun ω => F (R n ω) b) P :=
    cf.measurable.comp_aemeasurable ((mR n).prodMk aemeasurable_const)
  have mA : ∀ n, AEMeasurable (A n) P := by
    intro n
    have e : AEMeasurable (fun ω => Real.sqrt n • (a n ω-b)) P := by fun_prop
    have w : AEMeasurable (fun ω => H n ω (Real.sqrt n • (a n ω-b))) P :=
      (show Continuous (fun z : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι => z.1 z.2)
        by fun_prop).measurable.comp_aemeasurable ((mH n).prodMk e)
    exact (aemeasurable_const.mul ((mF n).sub (mFb n))).sub
      ((D.continuous.comp J.inv.continuous).measurable.comp_aemeasurable w)
  have mB : ∀ n, AEMeasurable (B n) P := by
    intro n
    exact (aemeasurable_const.mul ((mFb n).sub aemeasurable_const)).sub
      (aemeasurable_const.mul (aemeasurable_const.mul ((mR n).sub aemeasurable_const)))
  have mZ : Measurable (combined J D b r d) := by
    have mg : Measurable (fun z : EuclideanSpace ℝ ι × ℝ => grad z b) :=
      (gradContinuous.comp (continuous_id.prodMk continuous_const)).measurable
    exact ((influenceMap J D).continuous.measurable.comp mg).add (measurable_const.mul mY)
  obtain ⟨mz,ez,vz⟩ := combinedLaw reg model D mr mom d
  have j := meanLimit reg.independent reg.identical mZ mz
  rw [ez,hx,vz] at j
  have l := j.add_of_tendstoInMeasure_const (c := 0)
    (Delta.addSmall mA mB hA hB) (fun n => (mA n).add (mB n))
  simp only [add_zero,id_eq] at l
  refine Ratio.transfer l (fun n => aemeasurable_const.mul ((mF n).sub aemeasurable_const)) ?_
  filter_upwards [fl,fit] with ω hω hf
  filter_upwards [hω.1] with n hr
  simp only [Pi.add_apply,A,B,H,R,Y,curv]
  rw [combinedAvg J D b r d X n ω (a n ω) (hf n hr.exists)]
  simp only [map_smul,smul_eq_mul]
  ring

end TopicsSampling.Logit
