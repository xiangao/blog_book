import TopicsLean.LogOdds
import TopicsLean.PoissonFE

namespace TopicsLean.CBPSBalance
open Finset Real Logit

variable {T C : Type*} [Fintype T] [Fintype C]

/-- For ATC let a,b be the control logits on treated and control rows.
    u,v are the changes in those indices in a common parameter direction.
    We omit the constant divisor equal to the number of controls. -/
noncomputable def objective (a : T → ℝ) (b : C → ℝ) :=
  (∑ i, exp (a i)) - ∑ j, b j

theorem direction (a u : T → ℝ) (b v : C → ℝ) :
    HasDerivAt (fun s => objective (fun i => a i+u i*s) (fun j => b j+v j*s))
      ((∑ i, prob (a i)/(1-prob (a i))*u i) - ∑ j, v j) 0 := by
  simp_rw [LogOdds.odds]
  apply HasDerivAt.sub
  · apply HasDerivAt.sum
    intro i _
    simpa [mul_comm] using PoissonFE.countSlope (a i) (u i) 0
  · apply HasDerivAt.sum
    intro j _
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (v j)).const_add (b j))

/-- If the direction balances, a unit step cannot decrease the objective.
    It strictly increases it whenever a treated logit changes. -/
theorem minimum (a u : T → ℝ) (b v : C → ℝ)
    (bal : (∑ i, prob (a i)/(1-prob (a i))*u i) = ∑ j, v j) :
    objective a b ≤ objective (a+u) (b+v) ∧
    ((∃ i, u i ≠ 0) → objective a b < objective (a+u) (b+v)) := by
  simp_rw [LogOdds.odds] at bal
  have h (i : T) (_ : i ∈ univ) : exp (a i)*(u i+1) ≤ exp (a i+u i) := by
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
  have p := sum_le_sum h
  simp only [objective,Pi.add_apply,mul_add,mul_one,sum_add_distrib,bal] at p ⊢
  refine ⟨by linarith,?_⟩
  rintro ⟨i,hi⟩
  have s : exp (a i)*(u i+1) < exp (a i+u i) := by
    rw [exp_add]
    exact mul_lt_mul_of_pos_left (add_one_lt_exp hi) (exp_pos _)
  have q := sum_lt_sum h ⟨i,mem_univ _,s⟩
  simp only [mul_add,mul_one,sum_add_distrib,bal] at q
  linarith

/-- Nearest selection on an exactly balancing logit can lose balance.
    Two treated rows at 0 and 2, two control rows at 1. All odds are one.
    Each control chooses the first tied donor. -/
theorem nearest :
    let r := prob 0 / (1-prob 0)
    r+r = 2 ∧ r*0+r*2 = 1+1 ∧ (2:ℝ)*0 ≠ 1+1 := by
  norm_num [LogOdds.odds]

end TopicsLean.CBPSBalance
