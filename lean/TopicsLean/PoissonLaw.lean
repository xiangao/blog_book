import TopicsLean.PoissonFE
open Finset Real ProbabilityTheory
open scoped NNReal
namespace TopicsLean.PoissonLaw

variable {T : Type*} [Fintype T]

noncomputable def W (η : T → ℝ) := ∑ j, exp (η j)
noncomputable def prob (η : T → ℝ) (j : T) := exp (η j)/W η
noncomputable def cell (η : T → ℝ) (y : T → ℕ) :=
  (Nat.multinomial univ y : ℝ) * ∏ j, (prob η j)^(y j)
noncomputable def joint (a : ℝ) (η : T → ℝ) (y : T → ℕ) :=
  ∏ j, poissonPMFReal ⟨exp (a+η j),(exp_pos _).le⟩ (y j)
noncomputable def score (η : T → ℝ) (y : T → ℕ) :=
  (∑ j, (y j:ℝ)*η j) - (∑ j, (y j:ℝ))*log (W η)

variable [Nonempty T]

theorem pos (η : T → ℝ) : 0 < W η :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem normalized (η : T → ℝ) : ∑ j, prob η j = 1 := by
  unfold prob
  rw [← sum_div]
  exact div_self (pos η).ne'

theorem sums [DecidableEq T] (η : T → ℝ) (n : ℕ) :
    ∑ y ∈ piAntidiag (univ : Finset T) n, cell η y = 1 := by
  simpa only [normalized,one_pow] using
    (sum_pow_eq_sum_piAntidiag univ (prob η) n).symm

noncomputable def rate (a : ℝ) (η : T → ℝ) : ℝ≥0 :=
  ⟨exp a * W η, mul_nonneg (exp_pos _).le (pos η).le⟩

/-- Factor the product of independent Poisson masses into the law of
    their sum and a multinomial allocation at that sum. -/
theorem factor (a : ℝ) (η : T → ℝ) (y : T → ℕ) :
    joint a η y = poissonPMFReal (rate a η) (∑ j, y j) * cell η y := by
  have hr : 0 < (rate a η : ℝ) := mul_pos (exp_pos a) (pos η)
  have mult : (∏ j, (Nat.factorial (y j):ℝ)) * (Nat.multinomial univ y : ℝ) =
      Nat.factorial (∑ j, y j) := by exact_mod_cast Nat.multinomial_spec univ y
  have hf : 0 < ∏ j, (Nat.factorial (y j):ℝ) :=
    prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
  have hm : 0 < (Nat.multinomial univ y:ℝ) := by exact_mod_cast Nat.multinomial_pos _ _
  have r (j : T) : exp (a+η j) = (rate a η : ℝ) * prob η j := by
    rw [exp_add,prob,show (rate a η:ℝ) = exp a * W η from rfl]
    field_simp [(pos η).ne']
    ring
  have s : ∑ j, exp (a+η j) = (rate a η : ℝ) := by
    simp only [r,← mul_sum,normalized,mul_one]
  change (∏ j, exp (-exp (a+η j)) * exp (a+η j)^(y j) / (Nat.factorial (y j):ℝ)) = _
  simp only [cell,poissonPMFReal,prod_div_distrib,prod_mul_distrib,← Real.exp_sum,
    sum_neg_distrib,s,← mult]
  simp only [r,mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← mul_sum,normalized,mul_one]
  field_simp
  ring

theorem conditional [DecidableEq T] (a : ℝ) (η : T → ℝ) (y : T → ℕ) :
    joint a η y / (∑ z ∈ piAntidiag univ (∑ j, y j), joint a η z) = cell η y := by
  have den : (∑ z ∈ piAntidiag univ (∑ j, y j), joint a η z) =
      poissonPMFReal (rate a η) (∑ j, y j) := by
    rw [← mul_one (poissonPMFReal _ _)]
    rw [← sums η (∑ j, y j),mul_sum]
    apply sum_congr rfl
    intro z hz
    rw [factor,(mem_piAntidiag.mp hz).1]
  have hr : 0 < rate a η := show 0 < exp a * W η from mul_pos (exp_pos _) (pos η)
  rw [den,factor,mul_div_cancel_left₀ _ (poissonPMFReal_pos hr).ne']

theorem logCell (η : T → ℝ) (y : T → ℕ) :
    log (cell η y) = log (Nat.multinomial univ y) + score η y := by
  have p (j : T) : 0 < prob η j := div_pos (exp_pos _) (pos η)
  have hm : 0 < (Nat.multinomial univ y:ℝ) := by exact_mod_cast Nat.multinomial_pos _ _
  rw [cell,log_mul hm.ne' (prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (p j).ne'),
    log_prod univ (fun j => prob η j ^ y j) (fun j _ => pow_ne_zero _ (p j).ne')]
  simp only [log_pow,prob,log_div (exp_pos _).ne' (pos η).ne',log_exp,mul_sub,
    sum_sub_distrib,← sum_mul,score]

end TopicsLean.PoissonLaw
