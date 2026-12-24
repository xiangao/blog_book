import TopicsLean.Panel

namespace TopicsLean.WithinSlope
open Finset Panel Matrix

variable {I : Type*} [Fintype I] {T : I → Type*}
    [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

noncomputable def dev (x : ∀ i, T i → ℝ) (i : I) (t : T i) := x i t - avg (x i)
noncomputable def cross (x y : ∀ i, T i → ℝ) := ∑ i, ∑ t, dev x i t * y i t
noncomputable def quasi (θ : I → ℝ) (y : ∀ i, T i → ℝ) (i : I) (t : T i) :=
  y i t - θ i * avg (y i)

theorem zero (x : ∀ i, T i → ℝ) (v : I → ℝ) :
    (∑ i, ∑ t, dev x i t * v i) = 0 :=
  sum_eq_zero fun i _ => orthogonal (x i) (v i)

omit [Fintype I] in
theorem untouched (x : ∀ i, T i → ℝ) (θ v : I → ℝ) :
    quasi θ (dev x) = dev x ∧
    quasi θ (fun i (_ : T i) => v i) = fun i _ => (1-θ i)*v i := by
  constructor
  · funext i t
    have s : avg (dev x i) = 0 := by rw [avg, show (∑ t, dev x i t) = 0 from centered _,zero_div]
    rw [quasi,s,mul_zero,sub_zero]
  · funext i t
    have hn : (Fintype.card (T i) : ℝ) ≠ 0 := by positivity
    simp [quasi,avg,mul_div_cancel_left₀ _ hn,sub_mul]

theorem adjust (x y : ∀ i, T i → ℝ) (v : I → ℝ) :
    cross x (fun i t => y i t - v i) = cross x y := by
  simp only [cross,mul_sub,sum_sub_distrib,zero x v,sub_zero]

theorem numerators (x y : ∀ i, T i → ℝ) (θ : I → ℝ) :
    cross x (quasi θ y) = cross x y ∧ cross x y = cross x (dev y) :=
  ⟨adjust x y (fun i => θ i * avg (y i)),(adjust x y (fun i => avg (y i))).symm⟩

noncomputable def loss (x y : ∀ i, T i → ℝ) (θ v : I → ℝ) (b : ℝ) :=
  ∑ i, ∑ t, (quasi θ y i t - dev x i t * b - (1-θ i)*v i)^2

/-- A shift of the within slope leaves the group-constant block alone. -/
theorem step (x y : ∀ i, T i → ℝ) (θ v : I → ℝ) (b h : ℝ) :
    loss x y θ v (b+h) = loss x y θ v b + h^2 * cross x (dev x) -
      2*h*(cross x y - b*cross x (dev x)) := by
  have e := adjust x (quasi θ y) (fun i => (1-θ i)*v i)
  rw [(numerators x y θ).1] at e
  rw [← e]
  simp only [loss,cross,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  ring

theorem unique (x y : ∀ i, T i → ℝ) (θ v : I → ℝ) (b : ℝ) (rank : 0 < cross x (dev x)) :
    (∀ a, loss x y θ v b ≤ loss x y θ v a) ↔ b = cross x y / cross x (dev x) := by
  let r := cross x y / cross x (dev x)
  have normal : r * cross x (dev x) = cross x y := div_mul_cancel₀ _ rank.ne'
  have eq (a : ℝ) : loss x y θ v a = loss x y θ v r + (a-r)^2 * cross x (dev x) := by
    simpa only [normal,sub_self,mul_zero,sub_zero,add_sub_cancel] using step x y θ v r (a-r)
  constructor
  · intro h
    have h' := h r
    rw [eq b] at h'
    by_contra ne
    exact (not_le.mpr (lt_add_of_pos_right _ (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) rank))) h'
  · intro h a
    rw [show b = r from h,eq a]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) rank.le)

theorem fwl {U : Type*} (x y : ∀ i, T i → ℝ) (θ : I → ℝ) (v : U → I → ℝ) (b : ℝ) (u : U)
    (rank : 0 < cross x (dev x))
    (fit : ∀ c a, loss x y θ (v u) b ≤ loss x y θ (v a) c) :
    b = cross x (quasi θ y) / cross x (dev x) ∧
    b = cross x y / cross x (dev x) ∧ b = cross x (dev y) / cross x (dev x) := by
  have e := (unique x y θ (v u) b rank).mp (fun c => fit c u)
  rw [(numerators x y θ).1,← (numerators x y θ).2]
  exact ⟨e,e,e⟩

end TopicsLean.WithinSlope
