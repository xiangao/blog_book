import TopicsLean.Interactions

namespace TopicsLean.Centering
open TopicsLean.Interactions

variable {I : Type*} [Fintype I]

def loss (x y z : I → ℝ) (a b c d : ℝ) :=
  ∑ i, (z i - index a b c d (x i) (y i))^2

def minimizes (x y z : I → ℝ) (a b c d : ℝ) :=
  ∀ A B C D, loss x y z a b c d ≤ loss x y z A B C D

/-- The pairing works even when a minimizer is not unique. -/
theorem centeredFit (x y z : I → ℝ) (a b c d u v : ℝ) :
    minimizes x y z a b c d ↔
    minimizes (fun i => x i-u) (fun i => y i-v) z
      (index a b c d u v) (b+d*v) (c+d*u) d := by
  constructor
  · intro h A B C D
    simpa only [loss,recenter,uncenter] using
      h (index A B C D (-u) (-v)) (B-D*v) (C-D*u) D
  · intro h A B C D
    simpa only [loss,recenter] using
      h (index A B C D u v) (B+D*v) (C+D*u) D

/-- The residual from projecting the product on the lower-order terms. -/
def partialProduct (x y r : I → ℝ) :=
  (∃ a b c : ℝ, ∀ i, r i = x i*y i - (a+b*x i+c*y i)) ∧
  ∑ i, r i = 0 ∧ ∑ i, r i*x i = 0 ∧ ∑ i, r i*y i = 0

theorem centeredPartial (x y r : I → ℝ) (u v : ℝ) (h : partialProduct x y r) :
    partialProduct (fun i => x i-u) (fun i => y i-v) r := by
  obtain ⟨⟨a,b,c,h⟩,h₀,h₁,h₂⟩ := h
  refine ⟨⟨a+b*u+c*v-u*v,b-v,c-u,fun i => ?_⟩,h₀,?_,?_⟩
  · rw [h]; ring
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,h₀,h₁,zero_mul,sub_zero]
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,h₀,h₂,zero_mul,sub_zero]

/-- A nonzero product residual identifies the interaction from any
    fitted values whose errors are orthogonal to that residual. -/
theorem interactionCoef (x y z r : I → ℝ) (a b c d : ℝ) (h : partialProduct x y r)
    (rank : ∑ i, r i ^ 2 ≠ 0)
    (score : ∑ i, r i * (z i - index a b c d (x i) (y i)) = 0) :
    d = (∑ i, r i*z i) / ∑ i, r i ^ 2 := by
  obtain ⟨⟨A,B,C,h⟩,h₀,h₁,h₂⟩ := h
  have step (i : I) : r i * (z i - index a b c d (x i) (y i)) =
      r i*z i - d*r i^2 - (a+d*A)*r i -
      (b+d*B)*(r i*x i) - (c+d*C)*(r i*y i) := by
    unfold index
    rw [h]
    ring
  simp only [step, Finset.sum_sub_distrib, ← Finset.mul_sum,h₀,h₁,h₂,mul_zero,sub_zero] at score
  exact (eq_div_iff rank).mpr (sub_eq_zero.mp score).symm

/-- Any fixed covariance kernel, including diagonal squared errors
    or within-cluster error products. The design contributes r/r'r. -/
noncomputable def variance (r : I → ℝ) (K : I → I → ℝ) :=
  (∑ i, ∑ j, r i * K i j * r j) / (∑ i, r i^2)^2

theorem centeredVariance (x y z r : I → ℝ) (a b c d u v : ℝ)
    (kernel : (I → ℝ) → I → I → ℝ) :
    variance r (kernel (fun i => z i - index (index a b c d u v)
      (b+d*v) (c+d*u) d (x i-u) (y i-v))) =
    variance r (kernel (fun i => z i - index a b c d (x i) (y i))) := by
  simp only [recenter]

/-- Varying the fitted model along its residualized product column
    yields the score condition at every least-squares minimum. -/
theorem leastSquaresCoef (x y z r : I → ℝ) (a b c d : ℝ)
    (h : partialProduct x y r) (rank : 0 < ∑ i, r i ^ 2)
    (fit : minimizes x y z a b c d) :
    d = (∑ i, r i*z i) / ∑ i, r i ^ 2 := by
  apply interactionCoef x y z r a b c d h rank.ne'
  obtain ⟨A,B,C,hres⟩ := h.1
  let e := fun i => z i - index a b c d (x i) (y i)
  let S := ∑ i, r i * e i
  let R := ∑ i, (r i)^2
  have inc (t : ℝ) : 0 ≤ t^2*R - 2*t*S := by
    have eq (i : I) :
        (z i - index (a-t*A) (b-t*B) (c-t*C) (d+t) (x i) (y i))^2 =
        (e i)^2 + (t^2*(r i)^2 - 2*t*(r i*e i)) := by
      have move : z i - index (a-t*A) (b-t*B) (c-t*C) (d+t) (x i) (y i) =
          e i - t*r i := by
        unfold e index
        rw [hres]; ring
      rw [move]; ring
    have hh := fit (a-t*A) (b-t*B) (c-t*C) (d+t)
    simp only [loss,eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hh
    exact le_of_add_le_add_left (a := ∑ i, (e i)^2) (by simpa [e,R,S] using hh)
  have hr : 0 < R := rank
  have hs : 0 ≤ -S^2/R := by
    convert inc (S/R) using 1
    field_simp
    ring
  have hz : S^2 ≤ 0 := by linarith [(le_div_iff₀ hr).mp hs]
  exact sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg S))

end TopicsLean.Centering
