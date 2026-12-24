import TopicsLean.FirthExistence

namespace TopicsLean.Firth
open Finset Logit LogOdds Real Filter
noncomputable section
variable {I : Type*} [Fintype I]

def design (x : I → ℝ) (b : ℝ × ℝ) := fun i => line (x i) b

def fit (x y : I → ℝ) (b : ℝ × ℝ) := penalized x y (design x b)

theorem meanAdjustment (z h : ℝ) :
    h/2 * (curve z/density z) = h*(1/2-prob z) := by
  unfold curve
  rw [mul_div_cancel_left₀ _ (positive z).ne']
  ring

theorem stationary (x y : I → ℝ) (b : ℝ × ℝ) (h : ∃ i j, x i ≠ x j)
    (opt : ∀ c, fit x y c ≤ fit x y b) (d : ℝ × ℝ) :
    ∑ i, design x d i*(y i-prob (design x b i)+
      leverage x (design x b) i*(1/2-prob (design x b i))) = 0 := by
  apply IsLocalMax.hasDerivAt_eq_zero _ (score x y (design x b) (design x d) h)
  refine Eventually.of_forall fun t => ?_
  have sep (t : ℝ) : (fun i => design x b i+t*design x d i) =
      design x (b.1+t*d.1,b.2+t*d.2) := by
    ext i
    unfold design line
    simp only
    ring
  dsimp only
  rw [sep,sep]
  simpa [fit] using opt (b.1+t*d.1,b.2+t*d.2)

/-- Under the null slope the two leverages sum to the rank two.
    With no events this pins down the common probability. -/
theorem null (x : I → ℝ) (a : ℝ) (h : ∃ i j, x i ≠ x j)
    (opt : ∀ c, fit x 0 c ≤ fit x 0 (a,0)) :
    ((Fintype.card I:ℝ)+2)*prob a = 1 := by
  have z := stationary x 0 (a,0) h opt (1,0)
  have e := trace x (design x (a,0)) h
  simp only [design,line,zero_mul,add_zero,Pi.zero_apply,one_mul,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,← sum_mul] at z e
  rw [e] at z
  linarith

theorem constantFailure [Nonempty I] (x : I → ℝ) (b : ℝ × ℝ) :
    BernoulliFit.objective 0 (design x (b.1-1,b.2)) <
    BernoulliFit.objective 0 (design x b) := by
  have eq : design x (b.1-1,b.2) = design x b + (fun _ => -1) := by
    ext i
    simp [design,line]
    ring
  rw [eq]
  exact BernoulliFit.separated _ _ _ fun i => Or.inr ⟨rfl,by norm_num⟩

end
end TopicsLean.Firth
