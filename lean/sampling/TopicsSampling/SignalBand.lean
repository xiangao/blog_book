module
public import TopicsSampling.Innovation

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace TopicsSampling.Kalman
noncomputable section
variable {Ω I J : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → ℝ} {Y : J → Ω → ℝ}

theorem normalBand (m s z : ℝ) (hs : 0 < s) :
    gaussianReal m (s^2).toNNReal (Set.Icc (m-s*z) (m+s*z)) =
      gaussianReal 0 1 (Set.Icc (-z) z) := by
  have eq : (gaussianReal 0 1).map (fun x => m+s*x) =
      gaussianReal m (s^2).toNNReal := by
    rw [show (fun x => m+s*x) = (fun x => m+x) ∘ (fun x => s*x) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,
        gaussianReal_map_const_add,mul_zero,zero_add,mul_one]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg s)]
  rw [← eq,Measure.map_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext x
  simp only [Set.mem_preimage,Set.mem_Icc,sub_eq_add_neg,add_le_add_iff_left,
    ← mul_neg,mul_le_mul_iff_right₀ hs]

/-- A pointwise prediction band at fixed model parameters. Use any
    measurable event of the observation panel, including the whole space. -/
theorem pointwise (K : I → J → ℝ)
    (g : HasGaussianLaw (fun w => (fun i => X i w, fun j => Y j w)) P)
    (gain : ∀ i j, ∑ a, K i a * cov[Y a,Y j;P] = cov[X i,Y j;P]) (i : I)
    (s z : ℝ) (hs : 0 < s)
    (var : cov[X i,X i;P] - ∑ a, K i a * cov[Y a,X i;P] = s^2)
    {A : Set (J → ℝ)} (hA : MeasurableSet A) :
    let pred := fun w => lin (K i) Y w + ∫ u, err K X Y i u ∂P
    P ({w | X i w ∈ Set.Icc (pred w-s*z) (pred w+s*z)} ∩ (fun w j => Y j w) ⁻¹' A) =
      gaussianReal 0 1 (Set.Icc (-z) z) * P ((fun w j => Y j w) ⁻¹' A) := by
  intro pred
  let m := ∫ u, err K X Y i u ∂P
  have e : {w | X i w ∈ Set.Icc (pred w-s*z) (pred w+s*z)} =
      err K X Y i ⁻¹' Set.Icc (m-s*z) (m+s*z) := by
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_Icc,Set.mem_preimage,err,pred,m]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [e,conditionalLaw K g gain i measurableSet_Icc hA]
  rw [var,normalBand m s z hs]

end
end TopicsSampling.Kalman
