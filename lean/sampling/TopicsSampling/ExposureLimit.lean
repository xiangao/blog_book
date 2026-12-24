module
public import TopicsSampling.WageTest

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace TopicsSampling.Exposure
open Wage
noncomputable section
variable {J : Type*} [Fintype J]

/-- A row is a cluster. j indexes position, covariate stratum and arm
    for one target group and configuration. F counts eligible people
    before observing exposure, D counts those in the cell, Y totals
    their outcomes, all divided by group size. F repeats for both arms. -/
def row (F D Y : J → ℝ) : J × Fin 3 → ℝ := fun z => ![F z.1,D z.1,Y z.1] z.2
def cellMass (p d μ : J → ℝ) := row p d (fun j => d j * μ j)
def unit : J × Fin 3 → ℝ := fun z => ![(1:ℝ)/2,0,0] z.2
def loading (s w m : J → ℝ) : J × Fin 3 → ℝ :=
  fun z => s z.1 * ![m z.1,-w z.1*m z.1,w z.1] z.2
def aim (s p μ : J → ℝ) := ∑ j, s j * p j * μ j

theorem intercept (F D Y : J → ℝ) (h : ∑ j, F j = 2) : unit ⬝ᵥ row F D Y = 1 := by
  simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,unit,row,← mul_sum,h]

theorem form (s w m F D Y : J → ℝ) :
    loading s w m ⬝ᵥ row F D Y =
      ∑ j, s j*(F j*m j+w j*(Y j-D j*m j)) := by
  simp only [dotProduct,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  simp [Fin.sum_univ_succ,loading,row]
  ring

/-- The w's in form include the sample normalization for that arm.
    This identity uses one arm at a time. -/
theorem normalized (F D Y m b : J → ℝ) :
    (∑ j, (F j*m j+(b j/(b ⬝ᵥ D))*(Y j-D j*m j))) =
      F ⬝ᵥ m + (∑ j, b j*(Y j-D j*m j))/(b ⬝ᵥ D) := by
  simp only [sum_add_distrib,div_mul_eq_mul_div,← sum_div,dotProduct]

variable {p d μ b : J → ℝ}

theorem error (s w m : J → ℝ) (h : ∑ j, p j = 2) (bal : ∀ j, b j*d j = p j) :
    (loading s w m - aim s p μ • unit) ⬝ᵥ cellMass p d μ =
      ∑ j, (-s j*d j)*((w j-b j)*(m j-μ j)) := by
  rw [cellMass,sub_dotProduct,smul_dotProduct,smul_eq_mul,intercept _ _ _ h,mul_one,
    form,aim,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← bal j]
  ring

theorem eitherModel (s w m : J → ℝ) (h : ∑ j, p j = 2)
    (bal : ∀ j, b j*d j = p j) (ok : ∀ j, w j = b j ∨ m j = μ j) :
    loading s w m ⬝ᵥ cellMass p d μ = aim s p μ * (unit ⬝ᵥ cellMass p d μ) := by
  rw [← sub_eq_zero,← smul_eq_mul,← smul_dotProduct,← sub_dotProduct,error s w m h bal]
  apply sum_eq_zero
  intro j _
  rcases ok j with e|e <;> simp [e]

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
  {Z : J × Fin 3 → S → ℝ} {W V : ℕ → Ω → J → ℝ} {w v : J → ℝ}

omit [Fintype J] [IsProbabilityMeasure P] in
theorem converges (s : J → ℝ)
    (cw : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 w))
    (cv : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 v)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => loading s (W n ω) (V n ω)) atTop (𝓝 (loading s w v)) := by
  filter_upwards [cw,cv] with ω a c
  apply tendsto_pi_nhds.mpr
  rintro ⟨j,i⟩
  have x := tendsto_pi_nhds.mp a j
  have y := tendsto_pi_nhds.mp c j
  fin_cases i
  · exact y.const_mul _
  · exact (x.neg.mul y).const_mul _
  · exact x.const_mul _

theorem robust (s : J → ℝ) (h : Sample P X Z (cellMass p d μ))
    (tot : ∑ j, p j = 2) (bal : ∀ j, b j*d j = p j)
    (cw : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 w))
    (cv : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 v))
    (ok : ∀ j, w j = b j ∨ v j = μ j) :
    ∀ᵐ ω ∂P, Tendsto (fun n => fitted X Z
      (fun i u => loading s (W i u) (V i u)) unit n ω) atTop (𝓝 (aim s p μ)) :=
  consistent h (converges s cw cv)
    (by rw [cellMass,intercept _ _ _ tot];norm_num) (eitherModel s w v tot bal ok)

set_option maxHeartbeats 800000 in
/-- Studentize by the variance of fitted cluster scores. The product
    condition includes randomness of both arm normalizations. -/
theorem inference (s : J → ℝ) (h : Sample P X Z (cellMass p d μ))
    (tot : ∑ j, p j = 2) (bal : ∀ j, b j*d j = p j)
    (mw : ∀ n, AEMeasurable (W n) P) (mv : ∀ n, AEMeasurable (V n) P)
    (cw : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 b))
    (cv : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 μ))
    (rate : ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n : ℕ =>
      Real.sqrt n * ((W n ω j-b j)*(V n ω j-μ j))) atTop (𝓝 0))
    (pos : 0 < Var[fun ω => value Z (loading s b μ - aim s p μ • unit) (X 0 ω); P]) :
    TendstoInDistribution (test X Z (fun n ω => loading s (W n ω) (V n ω)) unit
      (aim s p μ)) atTop id (fun _ => P) (gaussianReal 0 1) := by
  refine student h ?_ (converges s cw cv) (by rw [cellMass,intercept _ _ _ tot];norm_num)
    (eitherModel s b μ tot bal (fun _ => Or.inl rfl)) ?_ pos
  · intro n
    apply aemeasurable_pi_iff.mpr
    rintro ⟨j,i⟩
    have x := aemeasurable_pi_iff.mp (mw n) j
    have y := aemeasurable_pi_iff.mp (mv n) j
    fin_cases i
    · exact aemeasurable_const.mul y
    · exact aemeasurable_const.mul (x.neg.mul y)
    · exact aemeasurable_const.mul x
  filter_upwards [rate] with ω l
  simp_rw [error _ _ _ tot bal,mul_sum]
  rw [← sum_const_zero (s := (univ : Finset J)) (M := ℝ)]
  apply tendsto_finsetSum
  intro j _
  have u := (l j).const_mul (-s j*d j)
  rw [mul_zero] at u
  exact u.congr fun n => by ring

end
end TopicsSampling.Exposure
