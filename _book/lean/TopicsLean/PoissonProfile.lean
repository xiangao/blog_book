import TopicsLean.PoissonLaw

open Finset Real Filter
open scoped Topology
namespace TopicsLean.PoissonLaw
open PoissonFE
variable {T I : Type*} [Fintype T] [Nonempty T] [Fintype I]

def total (y : T → ℕ) := ∑ j, (y j : ℝ)
noncomputable def constant (y : T → ℕ) :=
  total y * log (total y) - total y - log (Nat.multinomial univ y)

noncomputable def objective (η : T → ℝ) (y : T → ℕ) (a : ℝ) :=
  logLik (∑ t, (y t:ℝ)*η t) (total y) (W η) a

noncomputable def best (η : T → ℝ) (y : T → ℕ) :=
  log (cell η y) + constant y

noncomputable def choose (η : T → ℝ) (y : T → ℕ) (z : ℝ) :=
  if total y = 0 then z else log (total y/W η)

omit [Nonempty T] in
theorem nonneg (y : T → ℕ) : 0 ≤ total y := sum_nonneg fun _ _ => by positivity

theorem level (η : T → ℝ) (y : T → ℕ) :
    best η y = (∑ t, (y t:ℝ)*η t) - total y * log (W η) +
      (total y * log (total y) - total y) := by
  rw [best,logCell,constant,score,total]
  ring

theorem upper (η : T → ℝ) (y : T → ℕ) (a : ℝ) :
    objective η y a ≤ best η y := by
  rw [level]
  rcases (nonneg y).eq_or_lt with h|h
  · simp only [objective,logLik,← h,zero_mul,add_zero,sub_zero]
    exact sub_le_self _ (mul_pos (exp_pos _) (pos η)).le
  exact (profile _ _ _ h (pos η)).2 ⟨a,rfl⟩

theorem attain (η : T → ℝ) (y : T → ℕ) (hn : 0 < total y) (z : ℝ) :
    objective η y (choose η y z) = best η y := by
  rw [level,objective,choose,if_neg hn.ne',logLik,fittedTotal _ _ hn (pos η),
    log_div hn.ne' (pos η).ne']
  ring

/-- At zero total this is a limit along intercepts tending to minus
    infinity. All other intercepts already attain the profile. -/
theorem approach (η : T → ℝ) (y : T → ℕ) :
    Tendsto (fun z => objective η y (choose η y z)) atBot (𝓝 (best η y)) := by
  rcases (nonneg y).eq_or_lt with h|h
  · rw [level]
    simp only [objective,choose,logLik,← h,if_true,zero_mul,sub_zero,add_zero]
    simpa using (tendsto_const_nhds (x := ∑ j, (y j:ℝ)*η j)).sub
      (Real.tendsto_exp_atBot.mul_const (W η))
  · simp only [attain η y h]
    exact tendsto_const_nhds

theorem empty (η : T → ℝ) :
    cell η (fun _ => 0) = 1 ∧
    (∀ a, objective η (fun _ => 0) a < objective η (fun _ => 0) (a-1)) ∧
    (∀ j, Tendsto (fun a => exp (a + η j)) atBot (𝓝 0)) := by
  refine ⟨?_,?_,fun j => ?_⟩
  · simp [cell,Nat.multinomial]
  · simpa [objective,total] using fun a => allZero (W η) a (pos η)
  · simp_rw [exp_add]
    simpa using Real.tendsto_exp_atBot.mul_const (exp (η j))

/-- For fixed indices, the supremum over all unit intercepts is the
    conditional log likelihood plus a data-only constant. -/
theorem panel (η : I → T → ℝ) (y : I → T → ℕ) :
    IsLUB (Set.range (fun a : I → ℝ => ∑ i, objective (η i) (y i) (a i)))
      ((∑ i, log (cell (η i) (y i))) + ∑ i, constant (y i)) := by
  rw [← sum_add_distrib]
  constructor
  · rintro _ ⟨a,rfl⟩
    exact sum_le_sum fun i _ => upper _ _ _
  · intro b hb
    have h := tendsto_finset_sum (univ : Finset I) (fun i _ => approach (η i) (y i))
    apply le_of_tendsto h
    exact Eventually.of_forall fun z =>
      hb ⟨fun i => choose (η i) (y i) z,rfl⟩

theorem maximizing {B : Type*} (η : B → I → T → ℝ) (y : I → T → ℕ) (b : B)
    (F : B → ℝ) (h : ∀ c, IsLUB
      (Set.range (fun a : I → ℝ => ∑ i, objective (η c i) (y i) (a i))) (F c)) :
    (∀ c, F c ≤ F b) ↔
      ∀ c, ∑ i, log (cell (η c i) (y i)) ≤ ∑ i, log (cell (η b i) (y i)) := by
  have eq (c) := (h c).unique (panel (η c) y)
  simp only [eq,add_le_add_iff_right]

end TopicsLean.PoissonLaw
