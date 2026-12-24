import TopicsLean.Synthetic

namespace TopicsLean.Synthetic
open Finset
variable {I T : Type*} [Fintype I] [Fintype T]

/-- Signed weights for periods include the equal positive post weights
    and the negative pre weights. -/
noncomputable def contrast (y : T → ℝ) (d : I → T → ℝ) (u : I → ℝ) (l : T → ℝ) :=
  ∑ t, l t*(y t-∑ i, u i*d i t)

theorem orderEffect (y : T → ℝ) (d : I → T → ℝ)
    (u v : I → ℝ) (l m : T → ℝ) :
    (contrast y d v m - contrast y d u m) -
    (contrast y d v l - contrast y d u l) =
      ∑ t, (m t-l t)*∑ i, (u i-v i)*d i t := by
  simp only [contrast,sub_mul,sum_sub_distrib,mul_sub]
  abel

theorem weightedCenter (y x l : T → ℝ) (hl : ∑ t, l t = 1) :
    let b := ∑ t, l t*(y t-x t)
    ∑ t, l t*(y t-(x t+b)) = 0 := by
  intro b
  rw [offset l l y x hl]
  exact sub_self _

/-- Arbitrarily good pre-fit can move the estimated gap in either
    direction compared with a worse-fitting donor. -/
theorem noOrdering (a : ℝ) :
    ∃ y x z : Bool → ℝ, (y false-x false)^2 < (y false-z false)^2 ∧
      (y true-x true)-(y true-z true)=a :=
  ⟨fun _ => 0,fun _ => 0,fun t => if t then a else 1,by simp⟩

theorem exactRecovery (w l g τ : T → ℝ) :
    (∑ t, w t*(g t+τ t)) - ∑ t, l t*g t = (∑ t, w t*τ t) ↔
      ∑ t, w t*g t = ∑ t, l t*g t := by
  rw [bias]
  simp only [sub_mul,sum_sub_distrib,add_eq_left,sub_eq_zero]
end TopicsLean.Synthetic
