import TopicsLean.Regime

namespace TopicsLean.Regime
open Finset
noncomputable section

variable {I C : Type*} [Fintype I] [Fintype C]

/-- Overwrite the categorical transition by a single class, leaving
    subsequent conditional transitions fixed. The change depends on
    the continuation values, not just the local class probabilities. -/
theorem classGap (p r : C → ℝ) (c : C) (mass : ∑ l, p l = 1) :
    r c - ∑ l, p l*r l = ∑ l, p l*(r c-r l) := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul]

/-- Even a unique most probable class can reverse a treatment contrast. -/
theorem reversal :
    let p := (2:ℝ)/5
    let q := (1:ℝ)/5
    0 < p ∧ p < 1-p ∧ 0 < q ∧ q < 1-q ∧
    avg p 0 1 - avg q (1/4) (1/4) = 3/20 ∧
    0-(1:ℝ)/4 < 0 := by norm_num [avg]

/-- At a single visit, after other transitions are integrated out.
    w and v are consecutive state masses under the class rule, R is the
    conditional value given category, V and W are the continuation
    values under the full fitted law. -/
theorem visit (w v V W : I → ℝ) (p : I → C → ℝ) (k : I → C → I → ℝ) (c : I → C)
    (mass : ∀ i, ∑ l, p i l = 1)
    (push : ∀ j, v j = ∑ i, w i*k i (c i) j)
    (pull : ∀ i, V i = ∑ l, p i l*(∑ j, k i l j*W j)) :
    (∑ j, v j*W j) - (∑ i, w i*V i) =
    ∑ i, w i*(∑ l, p i l*((∑ j, k i (c i) j*W j)-(∑ j, k i l j*W j))) := by
  have e : (∑ j, v j*W j) = ∑ i, w i*(∑ j, k i (c i) j*W j) := by
    simp only [push,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [e,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [pull,← mul_sub]
  exact congrArg (w i * ·) (classGap (p i) (fun l => ∑ j, k i l j*W j) (c i) (mass i))

theorem accumulate (n : ℕ) (w V : ℕ → I → ℝ)
    (p : ℕ → I → C → ℝ) (k : ℕ → I → C → I → ℝ) (c : ℕ → I → C)
    (mass : ∀ t < n, ∀ i, ∑ l, p t i l = 1)
    (push : ∀ t < n, ∀ j, w (t+1) j = ∑ i, w t i*k t i (c t i) j)
    (pull : ∀ t < n, ∀ i, V t i = ∑ l, p t i l*(∑ j, k t i l j*V (t+1) j)) :
    (∑ i, w n i*V n i) - (∑ i, w 0 i*V 0 i) =
    ∑ t ∈ range n, ∑ i, w t i*(∑ l, p t i l*
      ((∑ j, k t i (c t i) j*V (t+1) j)-(∑ j, k t i l j*V (t+1) j))) := by
  rw [← sum_range_sub (fun t => ∑ i, w t i*V t i) n]
  exact sum_congr rfl fun t ht => visit _ _ _ _ _ _ _ (mass t (mem_range.mp ht))
    (push t (mem_range.mp ht)) (pull t (mem_range.mp ht))

/-- A Bernoulli transition with fitted probability p. -/
theorem oneDraw (p a b : ℝ) :
    (1-p)*(a-avg p a b)^2 + p*(b-avg p a b)^2 = p*(1-p)*(b-a)^2 := by
  unfold avg
  ring

theorem additive (p a b c d t s : ℝ) :
    avg p (a+b*t+d*s) (a+b*t+c+d*s) = a+b*t+c*p+d*s := by
  unfold avg
  ring

end
end TopicsLean.Regime
