module
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.ConditionalExpectation

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace TopicsSampling.Kalman
noncomputable section
variable {Ω I J : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → ℝ} {Y : J → Ω → ℝ}

def lin (K : J → ℝ) (Y : J → Ω → ℝ) (w : Ω) := ∑ j, K j * Y j w
def err (K : I → J → ℝ) (X : I → Ω → ℝ) (Y : J → Ω → ℝ) (i : I) (w : Ω) :=
  X i w - lin (K i) Y w

omit [IsProbabilityMeasure P] in
theorem residualLaw (K : I → J → ℝ)
    (g : HasGaussianLaw (fun w => (fun i => X i w, fun j => Y j w)) P) :
    HasGaussianLaw (fun w => (fun i => err K X Y i w, fun j => Y j w)) P := by
  let L : ((I → ℝ) × (J → ℝ)) →L[ℝ] ((I → ℝ) × (J → ℝ)) :=
    { toFun := fun p => (fun i => p.1 i - ∑ j, K i j * p.2 j,p.2)
      map_add' := by intros;ext <;> simp [mul_add,Finset.sum_add_distrib];ring
      map_smul' := by
        intro a p
        ext <;> simp [← Finset.mul_sum,mul_left_comm,mul_sub]
      cont := by fun_prop }
  exact g.map L


theorem orthogonal (K : I → J → ℝ)
    (g : HasGaussianLaw (fun w => (fun i => X i w, fun j => Y j w)) P)
    (gain : ∀ i j, ∑ a, K i a * cov[Y a,Y j;P] = cov[X i,Y j;P]) (i : I) (j : J) :
    cov[err K X Y i,Y j;P] = 0 := by
  have hy (a) := (g.snd.eval a).memLp_two.const_mul (K i a)
  have sum : MemLp (lin (K i) Y) 2 P := memLp_finsetSum _ (fun a _ => hy a)
  unfold err
  rw [covariance_fun_sub_left (g.fst.eval i).memLp_two sum (g.snd.eval j).memLp_two]
  unfold lin
  rw [covariance_fun_sum_left hy (g.snd.eval j).memLp_two]
  simp only [covariance_const_mul_left,gain,sub_self]

theorem innovation (K : I → J → ℝ)
    (g : HasGaussianLaw (fun w => (fun i => X i w, fun j => Y j w)) P)
    (gain : ∀ i j, ∑ a, K i a * cov[Y a,Y j;P] = cov[X i,Y j;P]) :
    IndepFun (fun w i => err K X Y i w) (fun w j => Y j w) P :=
  (residualLaw K g).indepFun_of_covariance_eval (orthogonal K g gain)


theorem conditionalCov (K : I → J → ℝ)
    (g : HasGaussianLaw (fun w => (fun i => X i w, fun j => Y j w)) P)
    (gain : ∀ i j, ∑ a, K i a * cov[Y a,Y j;P] = cov[X i,Y j;P]) (i l : I) :
    cov[err K X Y i,err K X Y l;P] =
    cov[X i,X l;P] - ∑ a, K i a * cov[Y a,X l;P] := by
  have hy (k a) := (g.snd.eval a).memLp_two.const_mul (K k a)
  have sum (k) : MemLp (lin (K k) Y) 2 P := memLp_finsetSum _ (fun a _ => hy k a)
  have hr := ((residualLaw K g).fst.eval i).memLp_two
  have z : cov[err K X Y i,lin (K l) Y;P] = 0 := by
    unfold lin
    rw [covariance_fun_sum_right (hy l) hr]
    simp only [covariance_const_mul_right,orthogonal K g gain,mul_zero,Finset.sum_const_zero]
  rw [show err K X Y l = X l - lin (K l) Y by rfl,covariance_sub_right hr
    (g.fst.eval l).memLp_two (sum l),z,sub_zero]
  unfold err
  rw [covariance_fun_sub_left (g.fst.eval i).memLp_two (sum i) (g.fst.eval l).memLp_two]
  unfold lin
  rw [covariance_fun_sum_left (hy i) (g.fst.eval l).memLp_two]
  simp only [covariance_const_mul_left]

/-- For every measurable event in the observed vector the prediction
    error has the same Gaussian law. Apply to any interval of errors. -/
theorem conditionalLaw (K : I → J → ℝ)
    (g : HasGaussianLaw (fun w => (fun i => X i w, fun j => Y j w)) P)
    (gain : ∀ i j, ∑ a, K i a * cov[Y a,Y j;P] = cov[X i,Y j;P]) (i : I)
    {B : Set ℝ} {A : Set (J → ℝ)} (hB : MeasurableSet B) (hA : MeasurableSet A) :
    let R := err K X Y i
    P (R ⁻¹' B ∩ (fun w j => Y j w) ⁻¹' A) =
      gaussianReal (∫ w, R w ∂P)
        (cov[X i,X i;P] - ∑ a, K i a * cov[Y a,X i;P]).toNNReal B *
        P ((fun w j => Y j w) ⁻¹' A) := by
  intro R
  have law : HasGaussianLaw R P := (residualLaw K g).fst.eval i
  have ind : IndepFun R (fun w j => Y j w) P :=
    (innovation K g gain).comp (measurable_pi_apply i) measurable_id
  rw [ind.measure_inter_preimage_eq_mul _ _ hB hA,← conditionalCov K g gain i i,
    covariance_self law.aemeasurable,← law.map_eq_gaussianReal,
    Measure.map_apply_of_aemeasurable law.aemeasurable hB]

end
end TopicsSampling.Kalman
