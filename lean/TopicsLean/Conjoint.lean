import Mathlib

namespace TopicsLean.Conjoint
open Finset
variable {A I : Type*} [Fintype A] [Nonempty A] [Fintype I]

/-- Chapter 39. Taking all ordered pairs makes the span the largest
    contrast, even for an attribute with only one level. -/
noncomputable def span (u : A → ℝ) :=
  univ.sup' univ_nonempty (fun p : A × A => u p.1 - u p.2)

theorem below (u : A → ℝ) (a b : A) : u a - u b ≤ span u :=
  le_sup' (fun p : A × A => u p.1 - u p.2) (mem_univ (a,b))

theorem attained (u : A → ℝ) : ∃ a b, span u = u a - u b := by
  obtain ⟨⟨a,b⟩,_,h⟩ := exists_mem_eq_sup' univ_nonempty
    (fun p : A × A => u p.1 - u p.2)
  exact ⟨a,b,h⟩

theorem coding (u : A → ℝ) (c : ℝ) :
    span (fun a => u a - c) = span u := by
  simp [span]

/-- The weighted sum of individual spans is at least the pooled span.
    Equality requires a common maximizing pair on all positive-weight rows. -/
theorem pool (w : I → ℝ) (u : I → A → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let v := fun a => ∑ i, w i*u i a
    span v ≤ ∑ i, w i*span (u i) ∧
    (span v = ∑ i, w i*span (u i) ↔
      ∃ a b, ∀ i, 0 < w i → u i a-u i b = span (u i)) := by
  intro v
  have gap (a b : A) :
      (∑ i, w i*span (u i)) - (v a-v b) =
      ∑ i, w i*(span (u i)-(u i a-u i b)) := by
    simp only [v,mul_sub,sum_sub_distrib]
  obtain ⟨a,b,h⟩ := attained v
  have nonneg (i : I) (_ : i ∈ univ) :
      0 ≤ w i*(span (u i)-(u i a-u i b)) :=
    mul_nonneg (hw i) (sub_nonneg.mpr (below _ _ _))
  have le : span v ≤ ∑ i, w i*span (u i) := by
    rw [h,← sub_nonneg,gap]
    exact sum_nonneg nonneg
  refine ⟨le,?_,?_⟩
  · intro he
    have hz := gap a b
    rw [← h,he,sub_self] at hz
    refine ⟨a,b,fun i hi => ?_⟩
    have z := (sum_eq_zero_iff_of_nonneg nonneg).mp hz.symm i (mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hi.ne')).symm
  · rintro ⟨c,d,e⟩
    have z := gap c d
    have eq : ∑ i, w i*(span (u i)-(u i c-u i d)) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rcases (hw i).eq_or_lt with hi|hi
      · rw [← hi,zero_mul]
      · rw [e i hi,sub_self,mul_zero]
    exact le.antisymm ((sub_eq_zero.mp (z.trans eq)).trans_le (below v c d))

omit [Fintype A] [Nonempty A] in
/-- Orthogonal least-squares projection is linear in the response
    for a common design. Use the same coefficient-extraction map for
    every respondent, then optionally recenter within attribute. -/
theorem commonDesign {T : Type*} (L : (T → ℝ) →ₗ[ℝ] (A → ℝ))
    (w : I → ℝ) (y : I → T → ℝ) :
    L (∑ i, w i • y i) = ∑ i, w i • L (y i) := by simp

/-- The unrestricted level indicators in an additive fit absorb the
    mean residual at each level. With a common distribution of the
    remaining attributes, the fitted difference is their marginal effect.
    y may include arbitrary interactions. -/
theorem marginal (p y z k : I → ℝ) (a b : ℝ) (mass : ∑ i, p i=1)
    (fitY : ∑ i, p i*(y i-a-k i)=0) (fitZ : ∑ i, p i*(z i-b-k i)=0) :
    a-b = ∑ i, p i*(y i-z i) := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul] at *
  linarith

/-- Fractional factorial: a profile never shown can change a uniformly
    weighted marginal effect while every observed rating stays fixed. -/
theorem missing (p y z : I → ℝ) (j : I) [DecidableEq I] (c : ℝ) :
    let changed := fun i => y i + if i=j then c else 0
    (∀ i, i ≠ j → changed i = y i) ∧
    (∑ i, p i*(changed i-z i)) - (∑ i, p i*(y i-z i)) = p j*c := by
  intro changed
  constructor
  · intro i hi; simp [changed,hi]
  · rw [← sum_sub_distrib]
    have e (i : I) : p i*(changed i-z i)-p i*(y i-z i) =
        if i=j then p i*c else 0 := by
      unfold changed; split <;> ring
    simp_rw [e]
    simp

/-- Two attributes with positive total span for both respondents.
    Opposite slopes on the first attribute cancel, increasing the second
    pooled share even with noiseless individual utilities. -/
theorem shares :
    let share := fun x y : ℝ => |x|/(|x|+|y|)
    share ((1 + -1)/2) 1 = 0 ∧ (share 1 1 + share (-1) 1)/2 = 1/2 ∧
    share 1 ((1 + -1)/2) = 1 ∧ (share 1 1 + share 1 (-1))/2 = 1/2 := by
  norm_num

end TopicsLean.Conjoint
