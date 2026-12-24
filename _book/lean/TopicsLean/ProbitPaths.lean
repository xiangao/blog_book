import TopicsLean.ProbitFit

namespace TopicsLean.Paths
open Finset Probit

/-- A common index shift, at a fixed parameter draw, after averaging
    over arbitrary baseline indices and positive rescalings. -/
theorem ordered {I : Type*} [Fintype I] [Nonempty I] (x d : I → ℝ)
    (hd : ∀ i, 0 < d i) :
    StrictMono (fun a => ∑ i, Φ ((x i+a)/d i)) := by
  intro a b h
  exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    ProbitFit.increasing (div_lt_div_of_pos_right (by linarith) (hd i))

theorem signs {I : Type*} [Fintype I] [Nonempty I] (x d : I → ℝ)
    (hd : ∀ i, 0 < d i) (a b c : ℝ) :
    let r := fun t s : ℝ => ∑ i, Φ ((x i+(a*t+b*c*s))/d i)
    (∀ t, 0 < r t 1-r t 0 ↔ 0 < b*c) ∧
    (∀ s, 0 < r 1 s-r 0 s ↔ 0 < a) ∧
    (0 < r 1 1-r 0 0 ↔ 0 < a+b*c) := by
  have e (u v : ℝ) : 0 < (∑ i, Φ ((x i+u)/d i)) - (∑ i, Φ ((x i+v)/d i)) ↔ v < u :=
    sub_pos.trans (ordered x d hd).lt_iff_lt
  dsimp only
  simp only [e]
  simp

end TopicsLean.Paths
