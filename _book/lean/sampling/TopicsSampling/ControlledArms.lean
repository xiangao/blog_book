module
public import TopicsSampling.ControlledBase

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
namespace TopicsSampling.Controlled
noncomputable section

variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Chapter 46, Eqs. 3–8. A is the treated event. B is the event M = m*
    at one common mediator level. V a is Y(a,m*). The second independence
    and positivity requirements use only the selected treatment arm.
    The conditional regressions use the observed outcome on each joint cell. -/
theorem twoArm (A B : Set Ω) (Y : Ω → ℝ) (V : Bool → Ω → ℝ)
    (g : G ≤ m) (ma : MeasurableSet A) (mb : MeasurableSet B)
    (iy : Integrable Y P) (mv : ∀ a, Measurable (V a)) (iv : ∀ a, Integrable (V a) P)
    (cons : ∀ a : Bool, V a =ᵐ[(P.restrict (if a then A else Aᶜ)).restrict B] Y)
    (treat : ∀ a : Bool, CondIndepFun G g
      ((if a then A else Aᶜ).indicator (fun _ => (1:ℝ))) (V a) P)
    (med : ∀ a : Bool, CondIndepFun G g (B.indicator (fun _ => (1:ℝ)))
      (V a) (P.restrict (if a then A else Aᶜ)))
    (pa : ∀ a : Bool, ∀ᵐ x ∂P, 0 < propensity P G (if a then A else Aᶜ) x)
    (pb : ∀ a : Bool, ∀ᵐ x ∂P.restrict (if a then A else Aᶜ),
      0 < propensity (P.restrict (if a then A else Aᶜ)) G B x) :
    Integrable (outcome P G A B Y) P ∧ Integrable (outcome P G Aᶜ B Y) P ∧
    (∫ x, outcome P G A B Y x - outcome P G Aᶜ B Y x ∂P) =
      ∫ x, V true x - V false x ∂P := by
  have cell (a : Bool) : Cell P G (if a then A else Aᶜ) B Y (V a) := by
    have arm : MeasurableSet (if a then A else Aᶜ) := by
      cases a
      · exact ma.compl
      · exact ma
    exact ⟨g,arm,mb,iy,iv a,cons a,
      ofIndependent g arm (mv a) (iv a) (treat a),
      ofIndependent g mb (mv a) (iv a).restrict (med a),pa a,pb a⟩
  exact ⟨integrable_condExp.congr (cell true).identify,
    integrable_condExp.congr (cell false).identify,(cell true).controlled (cell false)⟩

end
end TopicsSampling.Controlled
