import TopicsLean.Staggered
namespace TopicsLean.Staggered
open Finset
variable {I H : Type*} [Fintype I] [Fintype H]

/-- The dual vector a is one row of the least-squares map. Each column
    of X codes one relative time. The omitted group is coded as zero. -/
theorem dual (a y c e : I → ℝ) (x : H → I → ℝ) (b : H → ℝ)
    [DecidableEq H] (k : H)
    (model : ∀ i, y i = c i + (∑ j, x j i*b j) + e i)
    (fixed : ∑ i, a i*c i = 0) (score : ∑ i, a i*e i = 0)
    (unit : ∀ j, ∑ i, a i*x j i = if j=k then 1 else 0) :
    ∑ i, a i*y i = b k := by
  simp only [model,mul_add,sum_add_distrib,fixed,score,zero_add,add_zero]
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul,unit]

/-- Decompose the coefficient into reference effects and deviations.
    A pre-event coefficient can load on post-event deviations. -/
theorem dynamic (a y u : I → ℝ) (x effect : H → I → ℝ) (m : H → ℝ)
    [DecidableEq H] (k : H)
    (model : ∀ i, y i = u i + ∑ j, x j i*effect j i)
    (unit : ∀ j, ∑ i, a i*x j i = if j=k then 1 else 0) :
    (∑ i, a i*y i) = (∑ i, a i*u i) + m k +
      ∑ j, ∑ i, a i*x j i*(effect j i-m j) := by
  have e (j) : ∑ i, a i*x j i*(effect j i-m j) =
      (∑ i, a i*x j i*effect j i) - (if j=k then 1 else 0)*m j := by
    simp only [mul_sub (a _ * _) _ (m j),sum_sub_distrib,← sum_mul,unit]
  simp only [model,mul_add,sum_add_distrib,mul_sum,← mul_assoc,e,sum_sub_distrib]
  rw [sum_comm (f := fun i j => a i*x j i*effect j i)]
  simp

theorem signedWeights (a d : I → ℝ) (h : ∑ i, a i*d i = 1) :
    ∑ i, (a i*d i) = 1 ∧
    (∑ i, |a i*d i|) = 1 + 2*∑ i, max (-(a i*d i)) 0 := by
  refine ⟨h,?_⟩
  have e (v : ℝ) : |v| = v + 2 * max (-v) 0 := by
    rcases le_total 0 v with hv|hv
    · rw [abs_of_nonneg hv,max_eq_right (neg_nonpos.mpr hv)];ring
    · rw [abs_of_nonpos hv,max_eq_left (neg_nonneg.mpr hv)];ring
  simp_rw [e,sum_add_distrib,← mul_sum,h]

/-- Two cohorts, three dates. All ordered informative rectangles have
    positive squared weights, but the last effect for the early cohort
    has coefficient -1/2. -/
theorem negativeCell (x y z : ℝ) :
    let D : Fin 2 → Fin 3 → ℝ := ![![0,1,1],![0,0,1]]
    let Y : Fin 2 → Fin 3 → ℝ := ![![0,x,y],![0,0,z]]
    let Q := ∑ i, ∑ j, ∑ t, ∑ s, (rectangle D i j s t)^2
    Q = 8 ∧
    (∑ i, ∑ j, ∑ t, ∑ s, rectangle D i j s t*rectangle Y i j s t)/Q =
      x - y/2 + z/2 := by
  norm_num [Fin.sum_univ_succ,rectangle]
  ring

/-- If response to the first spell persists, a current indicator or
    first date of adoption omits the exit date. -/
theorem reversal :
    let x : Fin 3 → ℝ := ![0,1,0]
    let y : Fin 3 → ℝ := ![0,1,1]
    let never : Fin 3 → ℝ := ![0,0,0]
    let response := fun d : Fin 3 → ℝ => d 2+2*d 1
    x 0 = y 0 ∧ x 1 = y 1 ∧ response x ≠ response y ∧
    x 2 = never 2 ∧ response x ≠ response never := by
  change (0:ℝ) = 0 ∧ (1:ℝ) = 1 ∧ (0:ℝ)+2*1 ≠ 1+2*1 ∧
    (0:ℝ) = 0 ∧ (0:ℝ)+2*1 ≠ 0+2*0
  norm_num

end TopicsLean.Staggered
