import TopicsLean.ProbitFit

open Real ProbabilityTheory Finset
namespace TopicsLean.PanelProbit
open Probit ProbitFit Panel

variable {T I K : Type*} [Fintype T] [Fintype I]

theorem expectedLoss (z w : T → ℝ) (ne : z ≠ w) :
    (∑ t, loss (Φ (z t)) (z t)) < ∑ t, loss (Φ (z t)) (w t) := by
  apply sum_lt_sum
  · intro t _
    by_cases h : z t = w t
    · rw [h]
    exact (population _ _ h).le
  · obtain ⟨t,h⟩ := Function.ne_iff.mp ne
    exact ⟨t,mem_univ t,population _ _ h⟩

/-- Changing the current value affects every generated mean within the
    unit. Other dates get only the mean component of the change. -/
theorem update [DecidableEq T] (x : T → ℝ) (j : T) (d : ℝ) :
    avg (fun t => x t + if t=j then d else 0) = avg x + d/Fintype.card T := by
  simp [avg,sum_add_distrib,add_div]

theorem average (z : I → ℝ) (s : ℝ) :
    HasDerivAt (fun d => avg fun i => Φ (z i+s*d))
      (avg (fun i => φ (z i))*s) 0 := by
  have h := (HasDerivAt.sum (u := univ) fun i _ => partialEffect (z i) s).div_const
    (Fintype.card I : ℝ)
  simpa [avg,φ,← sum_mul,div_mul_eq_mul_div] using h

/-- Simultaneous changes of the index and the slope coefficient along
    a parameter direction. Use a row of the design for dv and a
    coordinate vector for ds to obtain the delta-method gradient. -/
theorem gradient (z dv : I → ℝ) (s ds : ℝ) :
    HasDerivAt (fun a => avg (fun i => φ (z i+a*dv i))*(s+a*ds))
      (avg (fun i => φ (z i))*ds - s * avg (fun i => z i * φ (z i)*dv i)) 0 := by
  have h (i) : HasDerivAt (fun a => φ (z i+a*dv i)) (-(z i*φ (z i)*dv i)) 0 := by
    simpa [Function.comp_def] using (density (z i+0*dv i)).comp 0
      (((hasDerivAt_id' (0:ℝ)).mul_const (dv i)).const_add (z i))
  have g := (HasDerivAt.sum (u := univ) fun i _ => h i).div_const (Fintype.card I : ℝ)
  convert g.mul (((hasDerivAt_id' (0:ℝ)).mul_const ds).const_add s) using 1
  simp [avg,sum_neg_distrib]
  ring

/-- Each cluster contributes its entire score. The difference from
    summing contributions by row consists of the off-diagonal terms. -/
theorem variance [DecidableEq T] (u : I → T → ℝ) :
    (∑ i, (∑ t, u i t)^2) = (∑ i, ∑ t, (u i t)^2) +
      ∑ i, ∑ t, ∑ s ∈ univ.erase t, u i t * u i s := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sq,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [mul_sum,← add_sum_erase _ (fun s => u i t*u i s) (mem_univ t),sq]

theorem dependence :
    let a : Fin 2 → Fin 2 → ℝ := ![![1,1],![-1,-1]]
    let b : Fin 2 → Fin 2 → ℝ := ![![1,-1],![-1,1]]
    (∀ t, (∑ i, a i t) = 0 ∧ (∑ i, b i t) = 0 ∧
      (∑ i, (a i t)^2) = ∑ i, (b i t)^2) ∧
    (∑ i, (∑ t, a i t)^2) = 8 ∧ (∑ i, (∑ t, b i t)^2) = 0 := by
  norm_num [Fin.forall_fin_two,Fin.sum_univ_two]

/-- The latent normal model's marginal index divides by the total
    standard deviation, including at zero intercept variance. -/
theorem scaled (z b v : ℝ) :
    HasDerivAt (fun d => Φ ((z+b*d)/√(1+v)))
      (φ (z/√(1+v))*(b/√(1+v))) 0 := by
  convert partialEffect (z/√(1+v)) (b/√(1+v)) using 1
  funext d
  congr 1
  ring

end TopicsLean.PanelProbit
