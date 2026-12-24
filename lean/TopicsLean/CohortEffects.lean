import TopicsLean.Staggered
namespace TopicsLean.Staggered
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- With a never-treated reference path and an omitted last pre date,
    the saturated coefficient equals the direct gap contrast. -/
theorem reference (a c u v y y₀ z z₀ τ : ℝ)
    (treated : y = a+v+τ) (base : y₀ = a+u)
    (control : z = c+v) (ref : z₀ = c+u) :
    τ = (y-y₀)-(z-z₀) := by linarith

theorem leadBase (y y₀ y₁ z z₀ z₁ : ℝ) :
    (y-y₁)-(z-z₁) = ((y-y₀)-(z-z₀))-((y₁-y₀)-(z₁-z₀)) := by ring

/-- Parallel trends compares untreated changes. For switching designs
    define the reference path explicitly. Anticipation or carryover
    enters the contrast through deviations from that reference. -/
theorem pathContrast (target base counter counter₀ : ℝ)
    (y y₀ z z₀ w : I → ℝ) (parallel :
      counter-counter₀ = ∑ i, w i*(z i-z₀ i)) :
    (target-base)-(∑ i, w i*(y i-y₀ i)) =
      (target-counter)-(base-counter₀)-
      ∑ i, w i*((y i-z i)-(y₀ i-z₀ i)) := by
  have eq (i) : w i*((y i-z i)-(y₀ i-z₀ i)) = w i*(y i-y₀ i)-w i*(z i-z₀ i) := by ring
  simp_rw [eq,sum_sub_distrib,← parallel]
  ring

theorem preDirection (w : I → ℝ) (a b : ℝ) (y z : I → ℝ) :
    b-a-(∑ i, w i*(z i-y i)) = -(a-b-(∑ i, w i*(y i-z i))) := by
  simp only [mul_sub,sum_sub_distrib]
  ring

/-- A municipality can appear as a focal unit and many times as
    a donor. Multiply every appearance by its bootstrap multiplicity. -/
theorem resample (a : J → I → ℝ) (y : J → I → ℝ) (m d : I → ℝ)
    (b : ℝ) (rank : ∑ i, m i*d i ≠ 0) :
    (∑ j, ∑ i, m i * a j i * y j i)/(∑ i, m i*d i) - b =
      (∑ i, m i*((∑ j, a j i*y j i)-b*d i))/(∑ i, m i*d i) := by
  rw [sum_comm,div_sub' rank]
  simp only [mul_sub,sum_sub_distrib,mul_assoc,mul_left_comm (m _) b,mul_sum,mul_comm _ b]

/-- First-order effect of reweighting cells. dn includes all cells
    in a sampled cohort. -/
theorem reweight (n b dn db : I → ℝ) (m : ℝ)
    (total : ∑ i, n i*b i = m * ∑ i, n i)
    (rank : ∑ i, (n i+dn i) ≠ 0) :
    (∑ i, (n i+dn i)*(b i+db i))/(∑ i, (n i+dn i)) - m =
      (∑ i, (n i*db i + dn i*(b i-m) + dn i*db i))/(∑ i, (n i+dn i)) := by
  rw [div_sub' rank]
  simp only [add_mul,mul_add,sum_add_distrib,mul_sub,sum_sub_distrib,← sum_mul,total]
  ring

theorem jointSE (a b : I → ℝ) :
    ∑ i, (a i-b i)^2 = (∑ i, a i^2) + (∑ i, b i^2) - 2*∑ i, a i*b i := by
  simp only [sub_sq,sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum]
  ring

theorem sameMargins :
    let x : Fin 2 → ℝ := ![1,-1]
    (∑ i, x i^2) = (∑ i, (-x i)^2) ∧
    (∑ i, (x i-x i)^2) = 0 ∧ (∑ i, (x i-(-x i))^2) = 8 := by
  norm_num [Fin.sum_univ_succ]

end TopicsLean.Staggered
