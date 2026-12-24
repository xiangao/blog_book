import TopicsLean.Synthetic
namespace TopicsLean.Synthetic
open Finset
variable {I T J : Type*} [Fintype I] [Fintype T] [Fintype J]

/-- Sum the untreated low-rank surface against signed unit and date
    contrasts. Both contrasts sum to zero, so additive effects cancel. -/
theorem factorProduct (d a : I → ℝ) (p b : T → ℝ)
    (U : I → J → ℝ) (V : T → J → ℝ) (du : ∑ i, d i = 0) (pt : ∑ t, p t = 0) :
    (∑ i, ∑ t, d i*p t*(a i + b t + dotProduct (U i) (V t))) =
      ∑ j, (∑ i, d i*U i j)*(∑ t, p t*V t j) := by
  have eq (i t) : d i*p t*(a i + b t + dotProduct (U i) (V t)) =
      d i*a i*p t + d i*(p t*b t) + ∑ j, d i*U i j*(p t*V t j) := by
    rw [dotProduct,mul_add,mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun _ _ => by ring
  simp only [eq,sum_add_distrib,← mul_sum,pt,mul_zero,sum_const_zero,zero_add,← sum_mul,du]
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset T))]
  simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset J)),← sum_mul]
  rw [sum_comm]
  simp only [mul_sum,zero_mul,sum_const_zero,zero_add]

/-- Different factors can be matched on different sides. -/
theorem balance (u v : J → ℝ) (h : ∀ j, u j = 0 ∨ v j = 0) :
    ∑ j, u j*v j = 0 :=
  sum_eq_zero fun j _ => mul_eq_zero.mpr (h j)

theorem scalarBias (a b : J → ℝ) :
    (∑ j, a j * b j)^2 ≤ (∑ j, a j^2)*(∑ j, b j^2) := by
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq univ a b

/-- The inverse concentration is at most the number of donors.
    Lower variance under independent equal noise favors uniform weights. -/
theorem concentration (w : I → ℝ) (s : ∑ i, w i = 1)
    (h : ∀ i, 0 ≤ w i) :
    1 ≤ 1/(∑ i, w i^2) ∧ 1/(∑ i, w i^2) ≤ Fintype.card I := by
  have b := scalarBias w (fun _ => 1)
  simp only [mul_one,s,one_pow,sum_const,card_univ,nsmul_eq_mul] at b
  have pos : 0 < ∑ i, w i^2 := by
    by_contra! hn
    have z := mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    linarith
  rw [le_div_iff₀ pos,div_le_iff₀ pos,mul_comm (Fintype.card I : ℝ),one_mul]
  refine ⟨?_,b⟩
  calc
    _ ≤ ∑ i, w i := by
      refine sum_le_sum fun i hi => ?_
      have one := single_le_sum (f:=w) (fun j _ => h j) hi
      rw [s] at one
      exact sq_le (h i) one
    _ = _ := s

/-- Donor-only simulations cannot distinguish two possible variances
    of the treated innovation when every donor path is constant. -/
theorem calibration (a : ℝ) :
    let donor := fun _ : Fin 2 => (0:ℝ)
    let shock : Fin 2 → ℝ := ![a,-a]
    (∑ i, donor i ^ 2)/2 = 0 ∧ (∑ i, shock i)/2 = 0 ∧ (∑ i, shock i^2)/2 = a^2 := by
  norm_num [Fin.sum_univ_succ]

/-- Selecting a donor by the closest pre-treatment match can change
    an unbiased comparison into a biased one. Each donor has mean
    change zero across the two equally likely states. -/
theorem learned :
    let x : Fin 2 → Fin 2 → ℝ := ![![0,2],![2,0]]
    let y := fun (_ _ : Fin 2) => (1:ℝ)
    let change := fun s i => y s i - x s i
    (∀ i, (change 0 i + change 1 i)/2 = 0) ∧
    (∀ s i, i ≠ s → |x s s| < |x s i|) ∧
    (∑ s, change s s)/2 = 1 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro s i
    fin_cases s <;> fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]

end TopicsLean.Synthetic
