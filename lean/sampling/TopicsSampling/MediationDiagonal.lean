module
public import TopicsSampling.ControlledBase
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
namespace TopicsSampling.Controlled
noncomputable section

/-- An independent arm draw and a uniform mediator U. There are no baseline
    variables. Both arms have the same conditional law of U. -/
def uniform : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure uniform where
  measure_univ := by simp [uniform,Real.volume_Ioc]
instance : NullSingletonClass uniform := by unfold uniform; infer_instance

theorem supported {d : ℝ} (h : d ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) :
    0 < uniform (Metric.ball d r) := by
  have op := Metric.isOpen_ball (x := d) (ε := r) |>.inter (isOpen_Ioo (a := 0) (b := 1))
  have hp := op.measure_pos (μ := volume) ⟨d,Metric.mem_ball_self hr,h⟩
  rw [uniform,Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  exact hp.trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))

def flat (a : Bool) (_d _u : ℝ) : ℝ := if a then 1 else 0
def spike (a : Bool) (d u : ℝ) : ℝ := if a then (if u = d then 1 else 0) else 0

/-- The observed response equals the treatment at every mediator value
    under either schedule, so the same continuous regression works in both. -/
theorem observed (a : Bool) :
    (∀ u, spike a u u = flat a u u) ∧ Continuous (fun u => spike a u u) := by
  have e : ∀ u, spike a u u = flat a u u := by intro u; simp [spike,flat]
  exact ⟨e,by simp_rw [e]; exact continuous_const⟩

theorem fixed (a : Bool) (d : ℝ) : spike a d =ᵐ[uniform] fun _ => 0 := by
  cases a
  · exact EventuallyEq.rfl
  · exact (diagonalTrap (μ := uniform)).1 d

/-- For each fixed dose, independence holds both for treatment under
    any product randomization and for the mediator under each arm law. -/
theorem pointwise (ν : Measure Bool) [IsProbabilityMeasure ν] (a : Bool) (d : ℝ) :
    IndepFun Prod.fst (fun x : Bool × ℝ => spike a d x.2) (ν.prod uniform) ∧
    IndepFun id (spike a d) uniform ∧
    IndepFun Prod.fst (fun x : Bool × ℝ => flat a d x.2) (ν.prod uniform) ∧
    IndepFun id (flat a d) uniform := by
  have h : (fun x : Bool × ℝ => spike a d x.2) =ᵐ[ν.prod uniform] fun _ => 0 :=
    (measurePreserving_snd (μ := ν) (ν := uniform)).quasiMeasurePreserving.ae (fixed a d)
  exact ⟨(indepFun_const_right _ _).congr EventuallyEq.rfl h.symm,
    (indepFun_const_right _ _).congr EventuallyEq.rfl (fixed a d).symm,
    indepFun_const_right _ _,indepFun_const_right _ _⟩

/-- Both potential response means are constant in dose. The null set
    for the spike response depends on the dose. -/
theorem means (a : Bool) :
    (∀ d, Integrable (spike a d) uniform ∧ Integrable (flat a d) uniform ∧
      (∫ u, spike a d u ∂uniform) = 0 ∧
      (∫ u, flat a d u ∂uniform) = if a then 1 else 0) ∧
    Continuous (fun d => ∫ u, spike a d u ∂uniform) ∧
    Continuous (fun d => ∫ u, flat a d u ∂uniform) := by
  have e (d) := integral_eq_zero_of_ae (fixed a d)
  refine ⟨fun d => ⟨(integrable_const _).congr (fixed a d).symm,
    integrable_const _,e d,by simp [flat]⟩,?_,by unfold flat; exact continuous_const⟩
  simp_rw [e]
  exact continuous_const

/-- With the same observed data the two controlled effects differ
    even at every interior point of the common support. -/
theorem differentEffects (d : ℝ) :
    (∫ u, flat true d u - flat false d u ∂uniform) = 1 ∧
    (∫ u, spike true d u - spike false d u ∂uniform) = 0 := by
  constructor
  · simp [flat]
  · exact integral_eq_zero_of_ae ((fixed true d).sub (fixed false d) |>.trans
      (Eventually.of_forall fun _ => sub_self _))

end
end TopicsSampling.Controlled
