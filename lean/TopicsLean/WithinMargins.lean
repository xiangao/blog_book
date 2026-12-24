import TopicsLean.PanelBase
import TopicsLean.Interactions

namespace TopicsLean.WithinMargins
open Finset EconometricsGuide.Panel Interactions
variable {I K : Type*} [Fintype I] [Fintype K]
    {T : I → Type*} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

noncomputable def mean {A : Type*} [Fintype A] (y : A → ℝ) :=
  (∑ i, y i) / Fintype.card A

noncomputable def xbar (X : (i : I) → Matrix (T i) K ℝ) (i : I) (j : K) :=
  mean fun t => X i t j

noncomputable def intercept (X : (i : I) → Matrix (T i) K ℝ)
    (y : (i : I) → T i → ℝ) (b : K → ℝ) (i : I) :=
  mean (y i) - dotProduct (xbar X i) b

def dummy (X : (i : I) → Matrix (T i) K ℝ)
    (y : (i : I) → T i → ℝ) (b : K → ℝ) (a : I → ℝ) :=
  ∑ i, ∑ t, (y i t - dotProduct (X i t) b - a i)^2

noncomputable def within (X : (i : I) → Matrix (T i) K ℝ)
    (y : (i : I) → T i → ℝ) (b : K → ℝ) :=
  ∑ i, ∑ t, (y i t - mean (y i) - dotProduct (fun j => X i t j - xbar X i j) b)^2

/-- The date index may vary by unit. Demean each design column, including
    the product column, on that unit's own estimation dates. -/
theorem decompose (X : (i : I) → Matrix (T i) K ℝ) (y : (i : I) → T i → ℝ)
    (b : K → ℝ) (a : I → ℝ) :
    dummy X y b a = within X y b +
      ∑ i, (Fintype.card (T i):ℝ) * (intercept X y b i - a i)^2 := by
  unfold dummy within
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => withinProfileSSR (X i) (y i) b (a i)

theorem atMean (X : (i : I) → Matrix (T i) K ℝ) (y : (i : I) → T i → ℝ)
    (b : K → ℝ) : dummy X y b (intercept X y b) = within X y b := by
  simp [decompose]

theorem minima (X : (i : I) → Matrix (T i) K ℝ) (y : (i : I) → T i → ℝ)
    (b : K → ℝ) (a : I → ℝ) :
    (∀ c v, dummy X y b a ≤ dummy X y c v) ↔
      a = intercept X y b ∧ ∀ c, within X y b ≤ within X y c := by
  have nn (c v) : within X y c ≤ dummy X y c v := by
    rw [decompose]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => by positivity)
  constructor
  · intro h
    have hb := h b (intercept X y b)
    rw [atMean,decompose] at hb
    have z := le_of_add_le_add_left (hb.trans_eq (add_zero _).symm)
    refine ⟨funext fun i => ?_,fun c => (nn b a).trans ((h c _).trans_eq (atMean X y c))⟩
    have pos : (0:ℝ) < Fintype.card (T i) := by positivity
    have hi := (single_le_sum (f := fun j => (Fintype.card (T j):ℝ) *
      (intercept X y b j-a j)^2) (fun j _ => by positivity) (mem_univ i)).trans z
    have e := nonpos_of_mul_nonpos_right hi pos
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _)))).symm
  · rintro ⟨rfl,h⟩ c v
    rw [atMean]
    exact (h c).trans (nn c v)

theorem marginal [Nonempty I] (a x z : I → ℝ) (b c d : ℝ) :
    HasDerivAt (fun h => mean fun i => index (a i) b c d (x i+h) (z i))
      (b+d*mean z) 0 := by
  have h (i : I) : HasDerivAt (fun t => index (a i) b c d (x i+t) (z i)) (b+d*z i) 0 := by
    simpa [Function.comp_def] using (slope (a i) b c d (x i+0) (z i)).comp 0
      ((hasDerivAt_id' (0:ℝ)).const_add (x i))
  have r := (HasDerivAt.sum (u := univ) fun i _ => h i).div_const (Fintype.card I : ℝ)
  have ne : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simpa only [mean,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,add_div,
    mul_div_cancel_left₀ _ ne,mul_div_assoc] using r

theorem product (x y : ℝ) :
    (x*y-(x*y+0)/2) - (x-x/2)*(y-y/2) = x*y/4 := by ring

end TopicsLean.WithinMargins
