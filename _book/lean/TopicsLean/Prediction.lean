import Mathlib

namespace TopicsLean.Prediction
open Finset

/-- Chapter 48. On a finite mixture, decompose the second central
    moment into variation inside and across posterior draws. -/
theorem mixture {I J : Type*} [Fintype I] [Fintype J]
    (p m : I → ℝ) (q y : I → J → ℝ) (b : ℝ)
    (mass : ∀ i, ∑ j, q i j = 1)
    (mean : ∀ i, ∑ j, q i j * (y i j - m i) = 0) :
    ∑ i, p i * ∑ j, q i j * (y i j - b)^2 =
    ∑ i, p i * ((∑ j, q i j * (y i j - m i)^2) + (m i - b)^2) := by
  apply sum_congr rfl
  intro i _
  congr 1
  calc
    _ = ∑ j, (q i j * (y i j - m i)^2 +
        q i j * (y i j - m i) * (2*(m i-b)) + q i j * (m i-b)^2) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by simp_rw [sum_add_distrib,← sum_mul,mean,mass,zero_mul,one_mul,add_zero]

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- With centered L² variables, m is the random posterior location and
    e is a fresh centered error. Conditional centering gives orthogonality. -/
theorem existing (m e : H) (h : ⟪m,e⟫ = 0) :
    ⟪m+e,m+e⟫ = ⟪m,m⟫ + ⟪e,e⟫ := by
  simp [inner_add_left,inner_add_right,real_inner_comm m e,h]

theorem patient (a b : H) (t : ℝ) :
    ⟪a+t • b,a+t • b⟫ = ⟪a,a⟫ + 2*t*⟪a,b⟫ + t^2*⟪b,b⟫ := by
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm a b]
  ring

theorem fresh (m a b e : H) (t : ℝ) (h : ⟪m,a+t • b⟫ = 0)
    (he : ⟪m+(a+t • b),e⟫ = 0) :
    ⟪m+(a+t • b)+e,m+(a+t • b)+e⟫ =
    ⟪m,m⟫ + (⟪a,a⟫ + 2*t*⟪a,b⟫ + t^2*⟪b,b⟫) + ⟪e,e⟫ := by
  rw [existing _ _ he,existing _ _ h,patient]

theorem cholesky (x y r s t : ℝ) (h : r^2+s^2 = 1) :
    (x+t*y*r)^2+(t*y*s)^2 = x^2 + 2*t*x*y*r + t^2*y^2 := by
  linear_combination (t*y)^2 * h

theorem transform (a μ c k : ℝ) (hk : 0 < k) :
    c + k*((a-c)/k + μ/k) = a + μ := by
  field_simp
  ring

theorem ordering (old pop re err : ℝ) :
    old + err < pop + re + err ↔ old - pop < re := by
  constructor <;> intro <;> linarith

end TopicsLean.Prediction
