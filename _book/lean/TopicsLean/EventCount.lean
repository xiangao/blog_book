import TopicsLean.FirthRoots

namespace TopicsLean.Rare
open Real Finset Firth BernoulliFit Logit
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

def pair (y : I → ℝ) (j : I × Bool) := y j.1
def balanced (j : I × Bool) : ℝ := if j.2 then 1 else -1

/-- Duplicate each outcome at predictors -1 and 1. At every
    interior empirical fraction, the unique ML slope is zero. -/
theorem overlap (y : I → ℝ) (a : ℝ)
    (rate : ∑ i, y i = (Fintype.card I:ℝ)*prob a)
    (b : ℝ × ℝ) (diff : b ≠ (a,0)) :
    objective (pair y) (design balanced (a,0)) <
      objective (pair y) (design balanced b) := by
  apply BernoulliFit.stationary (Set.range (design (balanced (I:=I)))) _ _
    _ _ ⟨b,rfl⟩
  · intro e
    obtain ⟨i⟩ := ‹Nonempty I›
    have p := congrFun e (i,true)
    have q := congrFun e (i,false)
    simp [design,balanced,line] at p q
    apply diff
    ext <;> simp only <;> linarith
  rintro _ ⟨c,rfl⟩
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,design,line,balanced,pair,zero_mul,
    add_zero,ite_true,Bool.false_eq_true,ite_false]
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,rate]
  ring

/-- Keep exactly the same vector of labels. Assign the predictor
    by outcome instead. Now every finite candidate can be improved. -/
theorem sameCounts (y : I → ℝ) (hy : ∀ i, y i = 0 ∨ y i = 1) (b : ℝ × ℝ) :
    let x := fun j => 2*pair y j-1
    objective (pair y) (design x (b.1,b.2+1)) <
      objective (pair y) (design x b) := by
  intro x
  have e : design x (b.1,b.2+1) = design x b + x := by
    ext
    simp [design,line]
    ring
  rw [e]
  apply BernoulliFit.separated
  intro j
  rcases hy j.1 with e|e <;> norm_num [x,pair,e]

end
end TopicsLean.Rare
