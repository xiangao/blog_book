import TopicsLean.Conditional
import TopicsLean.LogOdds

open Real Finset
namespace TopicsLean.ConditionalPanel
open Logit Interactions

variable {T : Type*} [Fintype T] [DecidableEq T]

noncomputable def mass (a : ℝ) (η : T → ℝ) (s : Finset T) :=
  ∏ j, if j ∈ s then prob (a+η j) else 1-prob (a+η j)
noncomputable def weight (η : T → ℝ) (s : Finset T) := exp (∑ j ∈ s, η j)
noncomputable def common (a : ℝ) (η : T → ℝ) (k : ℕ) :=
  (∏ j, (1-prob (a+η j))) * exp (k*a)

theorem factor (a : ℝ) (η : T → ℝ) (s : Finset T) :
    mass a η s = common a η s.card * weight η s := by
  have eq (j : T) : (if j ∈ s then prob (a+η j) else 1-prob (a+η j)) =
      (1-prob (a+η j)) * exp (if j ∈ s then a+η j else 0) := by
    split
    · have h := (div_eq_iff (sub_pos.mpr (LogOdds.interior (a+η j)).2).ne').mp
        (LogOdds.odds (a+η j))
      exact h.trans (mul_comm _ _)
    · simp
  simp only [mass,eq,prod_mul_distrib,← exp_sum,← sum_filter]
  rw [show univ.filter (fun j => j ∈ s) = s by ext; simp]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,exp_add,common,weight,mul_assoc]

/-- Any number of successes. The denominator ranges over subsets of
    dates having exactly the observed cardinality. -/
theorem allocation (a : ℝ) (η : T → ℝ) (s : Finset T) :
    mass a η s / (∑ t ∈ powersetCard s.card univ, mass a η t) =
      weight η s / ∑ t ∈ powersetCard s.card univ, weight η t := by
  have hc : 0 < common a η s.card := mul_pos
    (prod_pos fun j _ => sub_pos.mpr (LogOdds.interior _).2) (exp_pos _)
  have den : (∑ t ∈ powersetCard s.card univ, mass a η t) =
      common a η s.card * ∑ t ∈ powersetCard s.card univ, weight η t := by
    rw [mul_sum]
    exact sum_congr rfl fun t ht => by rw [factor,(mem_powersetCard.mp ht).2]
  rw [den,factor,mul_div_mul_left _ _ hc.ne']

omit [DecidableEq T] in
theorem informative (η : T → ℝ) (s : Finset T) :
    0 < ∑ t ∈ powersetCard s.card univ, weight η t :=
  sum_pos (fun _ _ => exp_pos _) ⟨s,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩

theorem extremes (a : ℝ) (η : T → ℝ) (s : Finset T) (e : s = ∅ ∨ s = univ) :
    mass a η s / (∑ t ∈ powersetCard s.card univ, mass a η t) = 1 := by
  rw [allocation]
  have hw : weight η s ≠ 0 := (exp_pos _).ne'
  rw [sum_eq_single s,div_self hw]
  · intro t ht ne
    obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
    rcases e with rfl|rfl
    · exact (ne (card_eq_zero.mp card)).elim
    · exact (ne (eq_of_subset_of_card_le sub card.ge)).elim
  · exact fun h => (h (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩)).elim

omit [Fintype T] [DecidableEq T] in
theorem fixedShift (η : T → ℝ) (a : ℝ) (s : Finset T) :
    weight (fun j => η j + a) s = weight η s * exp (s.card*a) := by
  simp [weight,sum_add_distrib,exp_add]

theorem relative (a b c d x z u v : ℝ) :
    let l := fun t r => log (prob (index a b c d t r)/(1-prob (index a b c d t r)))
    l x z - l u v = b*(x-u)+c*(z-v)+d*(x*z-u*v) ∧
    HasDerivAt (fun t => l t z) (b+d*z) x ∧
    HasDerivAt (fun t => l x t) (c+d*x) z := by
  intro l
  simp only [l,LogOdds.logOdds]
  refine ⟨by unfold index; ring, slope _ _ _ _ _ _,?_⟩
  convert slope a c b d z x using 1
  funext t
  unfold index
  ring

/-- Age slope in the South, slope elsewhere and the regional contrast
    at a fixed age. The nuisance part must use the same averaging rows. -/
theorem age (a b c d x : ℝ) :
    index a b c d x 1 - index a b c d x 0 = c + d*x ∧
    deriv (fun t => index a b c d t 1) x = b+d ∧
    deriv (fun t => index a b c d t 0) x = b := by
  rw [(slope _ _ _ _ _ _).deriv,(slope _ _ _ _ _ _).deriv]
  unfold index
  exact ⟨by ring,by ring,by ring⟩

end TopicsLean.ConditionalPanel
