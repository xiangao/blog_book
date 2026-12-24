import TopicsLean.Panel
open Finset ProbabilityTheory MeasureTheory
namespace TopicsLean.RelativeCutoff
open Panel

variable {T : Type*} [Fintype T] [Nonempty T]

/-- A level shift shared by all dates leaves every classification unchanged. -/
theorem shift (x : T → ℝ) (c : ℝ) (t : T) :
    avg (fun s => x s+c) < x t+c ↔ avg x < x t := by
  have n : (Fintype.card T : ℝ) ≠ 0 := by positivity
  have h : avg (fun s => x s+c) = avg x+c := by
    simp [avg,sum_add_distrib]
    field_simp
    ring
  rw [h,add_lt_add_iff_right]

omit [Nonempty T] in
/-- The comparison uses the geometric mean of the rates. -/
theorem geometric (r : T → ℝ) (pos : ∀ t, 0 < r t) (t : T) :
    avg (fun s => Real.log (r s)) < Real.log (r t) ↔
      Real.exp (avg fun s => Real.log (r s)) < r t := by
  rw [Real.lt_log_iff_exp_lt (pos t)]

theorem low (x : T → ℝ) : ∃ t, x t ≤ avg x := by
  by_contra! h
  have p := sum_pos (s := univ) (f := fun t => x t-avg x)
    (fun t _ => sub_pos.mpr (h t)) univ_nonempty
  rw [centered] at p
  exact lt_irrefl _ p

theorem high (x : T → ℝ) :
    (∃ t, avg x < x t) ↔ ∃ t s, x t ≠ x s := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨s,hs⟩ := low x
    exact ⟨t,s,(hs.trans_lt ht).ne'⟩
  · rintro ⟨s,t,ne⟩
    by_contra! h
    have z : ∑ i, (avg x-x i) = 0 := by
      have e := congrArg Neg.neg (centered x)
      simpa only [← sum_neg_distrib,neg_sub,neg_zero] using e
    have eq := (sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (h i))).mp z
    exact ne ((sub_eq_zero.mp (eq s (mem_univ _))).symm.trans (sub_eq_zero.mp (eq t (mem_univ _))))

/-- Apply to any probability law on a state's trajectories, including
    a law conditional on covariates and a finite random intercept.
    Independent positive success probabilities would put positive
    mass on an impossible all-high sequence. -/
theorem dependent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : Ω → T → ℝ) (pos : ∀ t, 0 < P {ω | avg (x ω) < x ω t}) :
    ¬ iIndepSet (fun t => {ω | avg (x ω) < x ω t}) P := by
  intro h
  have all := h.meas_biInter univ
  have e : (⋂ i ∈ univ, {ω | avg (x ω) < x ω i}) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro ω hω
    obtain ⟨t,ht⟩ := low (x ω)
    exact (not_lt.mpr ht) (Set.mem_iInter.mp (Set.mem_iInter.mp hω t) (mem_univ t))
  rw [e,measure_empty] at all
  exact (prod_ne_zero_iff.mpr (fun i _ => (pos i).ne')) all.symm

theorem change : let x : Fin 3 → ℝ := ![1,2,0]
    let y : Fin 3 → ℝ := ![1,2,4]
    x 1 = y 1 ∧ avg x < x 1 ∧ y 1 < avg y := by
  norm_num [avg,Fin.sum_univ_succ]

end TopicsLean.RelativeCutoff
