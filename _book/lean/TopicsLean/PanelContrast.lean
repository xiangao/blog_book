import TopicsLean.Synthetic
namespace TopicsLean.Synthetic
open Finset
variable {I T : Type*} [Fintype I] [Fintype T]

/-- Normalize the two margins separately in the contrast even when
    their original masses in the objective are unequal. -/
theorem margin (w x : I → ℝ) (m n : ℝ)
    (bin : ∀ i, x i = 0 ∨ x i = 1)
    (yes : ∑ i, w i*x i = m) (no : ∑ i, w i*(1-x i) = n)
    (hm : m ≠ 0) (hn : n ≠ 0) (κ : ℝ) :
    let s := fun i => x i/m-κ*(1-x i)/n
    (∑ i, w i*s i) = 1-κ ∧ (∑ i, w i*s i*x i) = 1 := by
  intro s
  have e (i) : w i*s i = w i*x i/m-κ*(w i*(1-x i))/n := by unfold s; ring
  have b (i) : w i*s i*x i = w i*x i/m := by
    rcases bin i with h|h <;> simp [s,h,div_eq_mul_inv]
  constructor
  · simp only [e,sum_sub_distrib,← sum_div,← mul_sum,yes,no,
      mul_div_cancel_right₀ _ hn,div_self hm]
  · simp only [b,← sum_div,yes,div_self hm]

/-- The unscaled manuscript loss has the same slope formula as
    separate normalization. No invertibility of dummy columns needed. -/
theorem original (u D : I → ℝ) (v P : T → ℝ)
    (Y : I → T → ℝ) (a : I → ℝ) (b : T → ℝ) (τ κ A B M N : ℝ)
    (bin : ∀ i, D i = 0 ∨ D i = 1) (dates : ∀ t, P t = 0 ∨ P t = 1)
    (mode : κ = 0 ∨ κ = 1)
    (tr : ∑ i, u i*D i = A) (co : ∑ i, u i*(1-D i) = B)
    (post : ∑ t, v t*P t = M) (pre : ∑ t, v t*(1-P t) = N)
    (ha : A ≠ 0) (hb : B ≠ 0) (hm : M ≠ 0) (hn : N ≠ 0)
    (opt : ∀ a' b' τ', loss u v D P Y a b τ κ ≤ loss u v D P Y a' b' τ' κ) :
    let d := fun i => D i/A-(1-D i)/B
    let p := fun t => P t/M-κ*(1-P t)/N
    τ = ∑ i, ∑ t, (u i*d i)*(v t*p t)*Y i t := by
  intro d p
  have z := margin u D A B bin tr co ha hb 1
  simp only [one_mul,sub_self] at z
  have um : ∑ i, u i*d i = 0 := z.1
  have dm : ∑ i, u i*d i*D i = 1 := z.2
  have h := margin v P M N dates post pre hm hn κ
  have tm : κ * (∑ t, v t*p t) = 0 := by
    rw [show (∑ t, v t*p t) = 1-κ from h.1]
    rcases mode with h|h <;> simp [h]
  have pm : ∑ t, v t*p t*P t = 1 := h.2
  let r := fun i t => Y i t-κ*a i-b t-τ*D i*P t
  have score := directional (fun i t => u i*v t) r (fun i t => d i*p t) (by
    intro c
    have f := opt (fun i => a i-c*(1/A+1/B)*D i/N) (fun t => b t-c*p t/B)
      (τ+c*(1/A+1/B)*(1/M+κ/N))
    refine f.trans_eq ?_
    refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
    congr 2
    dsimp [r,d,p]
    ring)
  have eq (i : I) (t : T) :
      u i*v t*(d i*p t)*r i t =
       u i*d i*(v t*p t)*Y i t -
       u i*d i*a i*(κ*(v t*p t)) -
       u i*d i*(v t*p t*b t) -
       τ*(u i*d i*D i*(v t*p t*P t)) := by unfold r; ring
  simp only [eq,sum_sub_distrib,← mul_sum,tm,pm,mul_zero,mul_one,
    sum_const_zero,sub_zero,← sum_mul,um,dm,zero_mul] at score
  exact (sub_eq_zero.mp score).symm

end TopicsLean.Synthetic
