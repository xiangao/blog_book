import TopicsLean.Timing

open Matrix Finset
open scoped Matrix
namespace TopicsLean.TwoPosts
open PartialFit BalancedFit Panel Timing

def post : Fin 2 → Fin 4 → ℝ := ![![0,0,1,0],![0,0,0,1]]
def after : Fin 2 → Fin 4 := ![2,3]
noncomputable def change (z : Fin 4 → ℝ) (j : Fin 2) := z (after j) - (z 0 + z 1)/2

variable {I : Type*} [Fintype I]

noncomputable def cross (d : I → ℝ) (y : I × Fin 4 → ℝ) (k : Fin 2) :=
  ∑ i, (d i-avg d) * change (fun t => y (i,t)) k
noncomputable def variation (d : I → ℝ) := ∑ i, (d i-avg d)^2

/-- Left multiply the two normal equations by the rows (3/2,1/2)
    and (1/2,3/2). Each score compares one post date with the average
    of both pre dates. -/
theorem rotate (d : I → ℝ) (y : I × Fin 4 → ℝ) (k : Fin 2) :
    let s := (R (interactions d post))ᵀ *ᵥ y
    cross d y k = s k + (s 0+s 1)/2 := by
  intro s
  simp only [s,cross,mulVec,dotProduct,transpose_apply,Fintype.sum_prod_type,
    ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  simp only [Timing.residual]
  fin_cases k <;> norm_num [avg,change,post,after,Fin.sum_univ_succ,
    show (Fin.succ (2 : Fin 3)) = 3 from rfl] <;> ring

theorem recover (d : I → ℝ) (b : Fin 2 → ℝ) (k : Fin 2) :
    cross d (R (interactions d post) *ᵥ b) k = variation d * b k := by
  rw [variation,sum_mul,cross]
  apply sum_congr rfl
  intro i _
  simp only [mulVec,dotProduct,Timing.residual]
  fin_cases k <;> norm_num [avg,change,post,after,Fin.sum_univ_succ,
    show (![0,0,1,0] : Fin 4 → ℝ) 2 = 1 from rfl,
    show (![0,0,0,1] : Fin 4 → ℝ) 2 = 0 from rfl,
    show (![0,0,1,0] : Fin 4 → ℝ) 3 = 0 from rfl,
    show (![0,0,0,1] : Fin 4 → ℝ) 3 = 1 from rfl] <;> ring

variable [Nonempty I]

theorem formula (d : I → ℝ) (U : Submodule ℝ (I × Fin 4 → ℝ))
    (h : controls d post U) (y : I × Fin 4 → ℝ) (b : Fin 2 → ℝ)
    (rank : 0 < variation d) (fit : hasSlope (interactions d post) U y b) (k : Fin 2) :
    b k = cross d y k / variation d := by
  have eq := (normal _ _ U (partialled _ U (contain d post U h) h.2.2.2) y b).mp fit
  rw [eq_div_iff rank.ne',mul_comm,← recover,rotate,rotate]
  simp only [eq]

theorem identified (d : I → ℝ) (U : Submodule ℝ (I × Fin 4 → ℝ))
    (h : controls d post U) (y : I × Fin 4 → ℝ) (rank : 0 < variation d) :
    ∃! b, hasSlope (interactions d post) U y b := by
  refine PartialFit.identified _ _ _ (partialled _ U (contain d post U h) h.2.2.2) y ?_
  intro b c e
  funext k
  apply mul_left_cancel₀ rank.ne'
  rw [← recover d b k,← recover d c k]
  exact congrArg (fun y => cross d y k) e

/-- For a binary group indicator, the covariance over variance is
    the difference in the two arm means of the outcome change. -/
theorem groups (d : I → ℝ) (y : I × Fin 4 → ℝ)
    (binary : ∀ i, d i = 0 ∨ d i = 1)
    (nt : 0 < ∑ i, d i) (nc : 0 < ∑ i, (1-d i)) (k : Fin 2) :
    let z := fun i => change (fun t => y (i,t)) k
    cross d y k / variation d =
      (∑ i, d i * z i) / (∑ i, d i) - (∑ i, (1-d i) * z i) / (∑ i, (1-d i)) := by
  intro z
  have n : (0 : ℝ) < Fintype.card I := by positivity
  have count : (∑ i, (1-d i)) = (Fintype.card I : ℝ) - ∑ i, d i := by
    simp [sum_sub_distrib]
  have v : variation d = (∑ i, d i) * (∑ i, (1-d i)) / Fintype.card I := by
    have eq (i) : (d i-avg d)^2 = d i - 2*avg d*d i + (avg d)^2 := by
      rcases binary i with h|h <;> rw [h] <;> ring
    unfold variation
    simp only [eq]
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,
      card_univ,nsmul_eq_mul,avg,count]
    field_simp
    ring
  have h : cross d y k = (∑ i, d i * z i) - avg d * ∑ i, z i := by
    simp [cross,z,sub_mul,sum_sub_distrib,← mul_sum]
  rw [h,v,avg]
  have e : ∑ i, (1-d i)*z i = (∑ i, z i) - ∑ i, d i*z i := by
    simp [sub_mul,sum_sub_distrib]
  rw [e,count]
  rw [count] at nc
  field_simp
  ring

/-- Exact finite-sample estimation error under the additive design. -/
theorem errorTerm (d a : I → ℝ) (f : Fin 4 → ℝ) (τ : Fin 2 → ℝ)
    (e : I × Fin 4 → ℝ) (rank : 0 < variation d) (k : Fin 2) :
    let y := fun s : I × Fin 4 => a s.1 + f s.2 +
      d s.1 * (τ 0 * post 0 s.2 + τ 1 * post 1 s.2) + e s
    cross d y k / variation d = τ k + cross d e k / variation d := by
  intro y
  have ch (i : I) : change (fun t => y (i,t)) k =
      change f k + d i * τ k + change (fun t => e (i,t)) k := by
    fin_cases k
    · norm_num [change,after,y,post,
        show (![0,0,1,0] : Fin 4 → ℝ) 2 = 1 from rfl,
        show (![0,0,0,1] : Fin 4 → ℝ) 2 = 0 from rfl]
      ring
    · norm_num [change,after,y,post,
        show (![0,0,1,0] : Fin 4 → ℝ) 3 = 0 from rfl,
        show (![0,0,0,1] : Fin 4 → ℝ) 3 = 1 from rfl]
      ring
  have eq (i : I) : (d i-avg d) * change (fun t => y (i,t)) k =
      (d i-avg d) * (change f k + avg d * τ k) + (d i-avg d)^2 * τ k +
        (d i-avg d) * change (fun t => e (i,t)) k := by rw [ch]; ring
  unfold cross
  simp only [eq,sum_add_distrib,← sum_mul,centered,zero_mul,zero_add]
  change (variation d * τ k + cross d e k) / variation d = τ k + cross d e k / variation d
  field_simp
  ring

end TopicsLean.TwoPosts
