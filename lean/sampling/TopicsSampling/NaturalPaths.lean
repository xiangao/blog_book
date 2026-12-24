module
public import TopicsSampling.MarginalProbit

@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
namespace TopicsSampling.Natural
noncomputable section

variable {Ω U M : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace M]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Work within one baseline stratum. R describes the response type for
    treatment t, Y(t,m) = f(m,R). D is M(t) and Z is M(s). By exposure
    exchangeability and consistency the observed arm laws give the laws
    of D and Z, and the outcome regression q satisfies the displayed
    set integrals under D. We use joint response-type independence,
    stronger than separate mean independence for each fixed m. -/
theorem identify (D Z : Ω → M) (R : Ω → U) (f : M × U → ℝ) (q : M → ℝ)
    (d : Measurable D) (z : Measurable Z) (r : Measurable R)
    (mf : Measurable f) (withinArm : IndepFun D R P) (cross : IndepFun Z R P)
    (support : P.map Z ≪ P.map D)
    (it : Integrable (fun w => f (D w,R w)) P)
    (is : Integrable (fun w => f (Z w,R w)) P)
    (iq : Integrable q (P.map D))
    (reg : ∀ B, MeasurableSet B → (∫ m in B, q m ∂P.map D) =
      ∫ w in D ⁻¹' B, f (D w,R w) ∂P) :
    (∫ w, f (Z w,R w) ∂P) = ∫ m, q m ∂P.map Z := by
  have dd := d.prodMk r
  have zz := z.prodMk r
  have l := withinArm.map_prod_eq_prod_map_map d.aemeasurable r.aemeasurable
  have k := cross.map_prod_eq_prod_map_map z.aemeasurable r.aemeasurable
  have i : Integrable f ((P.map D).prod (P.map R)) := by
    rw [← l,integrable_map_measure mf.aestronglyMeasurable dd.aemeasurable]
    exact it
  have j : Integrable f ((P.map Z).prod (P.map R)) := by
    rw [← k,integrable_map_measure mf.aestronglyMeasurable zz.aemeasurable]
    exact is
  have a : q =ᵐ[P.map D] fun m => ∫ u, f (m,u) ∂P.map R := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => iq.integrableOn)
      (fun _ _ _ => i.integral_prod_left.integrableOn) ?_
    intro B h _
    have e := setIntegral_prod f (s:=B) (t:=univ) i.integrableOn
    rw [← l,setIntegral_map (h.prod MeasurableSet.univ)
      mf.aestronglyMeasurable dd.aemeasurable] at e
    have eq : (fun w => (D w,R w)) ⁻¹' (B ×ˢ (univ : Set U)) = D ⁻¹' B := by
      ext w
      simp
    rw [reg B h]
    simpa only [eq,setIntegral_univ] using e
  rw [← integral_map zz.aemeasurable mf.aestronglyMeasurable,k,integral_prod _ j]
  exact integral_congr_ae (support.ae_eq a).symm

open TopicsSampling.MarginalProbit

/-- Integrate the linear mediator disturbance before averaging over
    baseline rows. The treatment indices t and s need not agree. -/
theorem probit (index b μ σ : ℝ) :
    (∫ z, Φ (index+b*(μ+σ*z)) ∂gaussianReal 0 1) =
      Φ ((index+b*μ)/√(1+(b*σ)^2)) := by
  have mono : Monotone Φ := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  let g := fun x => Φ (index+b*μ+x)
  have mg : Measurable g := mono.measurable.comp (measurable_const.add measurable_id)
  have h := integral_map (μ:=gaussianReal 0 1) (φ:=fun z => (b*σ)*z)
    (by fun_prop) mg.aestronglyMeasurable
  rw [gaussianReal_map_const_mul,mul_zero,mul_one] at h
  dsimp only [g] at h
  rw [integrated] at h
  simp_rw [show ∀ z : ℝ, index+b*(μ+σ*z) = index+b*μ+b*σ*z from fun z => by ring]
  exact h.symm

end
end TopicsSampling.Natural
