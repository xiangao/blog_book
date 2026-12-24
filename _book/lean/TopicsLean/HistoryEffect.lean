import TopicsLean.MundlakProjection
import TopicsLean.ConditionalPanel

open ProbabilityTheory MeasureTheory Real Finset
namespace TopicsLean.HistoryEffect
open Logit

variable {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem independent {U H : MeasurableSpace Ω} (hu : U ≤ M) (hh : H ≤ M)
    (ind : Indep U H P) (v : Ω → ℝ) (hv : StronglyMeasurable[U] v)
    (_iv : Integrable v P) :
    P[v|H] =ᵐ[P] 0 ↔ (∫ ω, v ω ∂P) = 0 := by
  constructor
  · intro h
    rw [← integral_condExp (f := v) hh,integral_congr_ae h]
    simp
  · intro h
    rw [← show (fun _ : Ω => (∫ ω, v ω ∂P)) = 0 by funext; exact h]
    exact condExp_indep_eq hu hh hv ind

theorem centeredHistory {H : MeasurableSpace Ω} (le : H ≤ M) (v m : Ω → ℝ)
    (hm : StronglyMeasurable[H] m) (iv : Integrable v P) (im : Integrable m P) :
    P[v|H] =ᵐ[P] m ↔ P[v-m|H] =ᵐ[P] 0 := by
  have h := condExp_sub iv im H
  rw [condExp_of_stronglyMeasurable le hm im] at h
  constructor
  · intro e
    exact h.trans (e.mono fun ω he => by simp [he])
  · intro e
    exact (h.symm.trans e).mono fun ω he => sub_eq_zero.mp he

theorem substitute (α ψ xb mx v e : ℝ) :
    α+xb+v+e = (α+ψ)+xb+mx+(v-(ψ+mx))+e := by ring

theorem difference (α x y v z e f : ℝ) :
    (α+x+v+z+e)-(α+y+v+z+f) = x-y+(e-f) := by ring

/-- Ordering 00, 10, 01, 11. Logistic marginals 1/2 and 2/3
    alone do not fix the allocation of the single success. -/
theorem dependentPair :
    let p : Fin 4 → ℝ := ![1/6,1/6,1/3,1/3]
    let q : Fin 4 → ℝ := ![1/4,1/12,1/4,5/12]
    let valid := fun r : Fin 4 → ℝ => (∀ i, 0 < r i) ∧ (∑ i, r i) = 1 ∧
      r 1+r 3 = prob 0 ∧ r 2+r 3 = prob (log 2)
    valid p ∧ valid q ∧ p 3 = prob 0 * prob (log 2) ∧
    q 3 ≠ prob 0 * prob (log 2) ∧
    p 1/(p 1+p 2) = 1/3 ∧ q 1/(q 1+q 2) = 1/4 := by
  intro p q valid
  have a : p 2 = 1/3 := rfl
  have b : p 3 = 1/3 := rfl
  have c : q 2 = 1/4 := rfl
  have d : q 3 = 5/12 := rfl
  have r : valid p ∧ valid q := by
    dsimp only [valid]
    rw [a,b,c,d]
    norm_num [p,q,prob,Fin.sum_univ_succ,Fin.forall_fin_succ,exp_neg,exp_log]
  refine ⟨r.1,r.2,?_⟩
  rw [a,b,c,d]
  norm_num [p,q,prob,Fin.sum_univ_succ,Fin.forall_fin_succ,exp_neg,exp_log]

/-- With equal logit indices, conditioning on one success removes
    the intercept. Both the absolute probability and its unit-slope
    derivative change between the two intercepts. -/
theorem missingLevel :
    let alloc := fun a => prob a*(1-prob a)/(2*prob a*(1-prob a))
    (∀ a, alloc a = 1/2) ∧ prob 0 ≠ prob (log 2) ∧ density 0 ≠ density (log 2) := by
  refine ⟨?_,?_⟩
  · intro a
    have p := (LogOdds.interior a).1.ne'
    have q := (sub_pos.mpr (LogOdds.interior a).2).ne'
    dsimp
    field_simp
    ring
  · norm_num [density,prob,exp_neg,exp_log]

end TopicsLean.HistoryEffect
