import Mathlib

namespace TopicsLean.Staggered
open Finset
variable {I T : Type*} [Fintype I] [Fintype T]

theorem pairSum (x y : I → ℝ) (hx : ∑ i, x i = 0) :
    (∑ i, ∑ j, (x i-x j)*(y i-y j)) =
      2*Fintype.card I*∑ i, x i*y i := by
  have expand (i j : I) : (x i-x j)*(y i-y j) =
      x i*y i - x i*y j - x j*y i + x j*y j := by ring
  simp only [expand,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← sum_mul,← mul_sum,hx,zero_mul,sub_zero]
  ring

noncomputable def rectangle (x : I → T → ℝ) (i j : I) (s t : T) :=
  (x i t-x j t)-(x i s-x j s)

/-- Chapter 21. The double difference removes both fixed effects.
    When x is doubly centered, summing over all ordered rectangles
    gives a common multiple of the within cross-product. -/
theorem allPairs (x y : I → T → ℝ)
    (row : ∀ i, ∑ t, x i t = 0) (col : ∀ t, ∑ i, x i t = 0) :
    (∑ i, ∑ j, ∑ t, ∑ s, rectangle x i j s t*rectangle y i j s t) =
      2*Fintype.card T*(2*Fintype.card I)*(∑ i, ∑ t, x i t*y i t) := by
  have ht (i j : I) := pairSum (fun t => x i t-x j t) (fun t => y i t-y j t)
    (by rw [sum_sub_distrib,row,row,sub_zero])
  have hi (t : T) := pairSum (fun i => x i t) (fun i => y i t) (col t)
  simp only [rectangle,ht,← mul_sum]
  rw [mul_assoc (2*(Fintype.card T:ℝ))]
  congr 1
  calc
    _ = ∑ t, ∑ i, ∑ j, (x i t-x j t)*(y i t-y j t) := by
      rw [sum_comm (s := (univ : Finset T)) (t := (univ : Finset I))]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by simp_rw [hi]; rw [← mul_sum,sum_comm]

/-- Only rectangles where exposure changes differently between
    groups receive positive weight. No outcome model is imposed. -/
theorem twfe (D Y r : I → T → ℝ) (a : I → ℝ) (b : T → ℝ) (τ : ℝ)
    (fit : ∀ i t, D i t = r i t+a i+b t)
    (row : ∀ i, ∑ t, r i t = 0) (col : ∀ t, ∑ i, r i t = 0)
    (normal : (∑ i, ∑ t, r i t*Y i t) = τ*(∑ i, ∑ t, r i t*D i t)) :
    (∑ i, ∑ j, ∑ t, ∑ s, rectangle D i j s t*rectangle Y i j s t) =
      τ*(∑ i, ∑ j, ∑ t, ∑ s, (rectangle D i j s t)^2) := by
  have eq (i j : I) (s t : T) : rectangle D i j s t = rectangle r i j s t := by
    simp only [rectangle,fit]
    ring
  have sqr (i j : I) (s t : T) :
      (rectangle D i j s t)^2 = rectangle r i j s t * rectangle D i j s t := by
    rw [eq,sq]
  simp_rw [sqr]
  rw [allPairs _ _ row col]
  have left := allPairs r Y row col
  simp_rw [← eq] at left
  rw [left,normal]
  ring

def adopted (g t : ℕ) : ℤ := if g ≤ t then 1 else 0

/-- For early and late cohorts and ordered dates, there are exactly
    two ways to get an informative rectangle. A sentinel beyond the
    last date represents a never adopter. -/
theorem switches (g h s t : ℕ) (order : g < h) (dates : s < t) :
    (adopted g t-adopted h t)-(adopted g s-adopted h s) =
      if s < g ∧ g ≤ t ∧ t < h then 1
      else if g ≤ s ∧ s < h ∧ h ≤ t then -1 else 0 := by
  unfold adopted
  split_ifs <;> omega

/-- Common untreated trends. Early treatment may have effects in
    both periods. A nonzero lead effect on the later cohort also
    changes the comparison. -/
theorem contamination (a b u v x y lead τ : ℝ) :
    ((b+v+τ)-(b+u+lead))-((a+v+y)-(a+u+x)) =
      τ-lead-(y-x) := by ring

/-- All retained rectangles preserve their raw counts. -/
theorem dropAlways (S A m n : ℝ) (hs : 0 < S) (ha : 0 < A) :
    let total := (S*m+A*n)/(S+A)
    (total-A/(S+A)*n)/(1-A/(S+A)) = m ∧
    m-total = A/(S+A)*(m-n) := by
  intro total
  have h : S+A ≠ 0 := by positivity
  have e : 1-A/(S+A) = S/(S+A) := by field_simp
  unfold total
  rw [e]
  constructor <;> field_simp
  ring

/-- Event-time weights are the number of exposed units still in
    support at each horizon for the simple cell average. -/
theorem aggregate (n v : I → T → ℝ) (h : T → ℝ)
    (event : ∀ t, (∑ i, n i t*v i t) = (∑ i, n i t)*h t) :
    (∑ i, ∑ t, n i t*v i t)/(∑ i, ∑ t, n i t) =
      (∑ t, (∑ i, n i t)*h t)/(∑ t, ∑ i, n i t) := by
  simp_rw [← event]
  rw [sum_comm,sum_comm (f:=n)]

/-- If controls switch by a later horizon, subtracting their
    changes also subtracts a weighted mean of their effects. -/
theorem laterSwitch (w x y : I → ℝ) (τ trend : ℝ)
    (mass : ∑ i, w i = 1) :
    trend+τ-(∑ i, w i*(trend+x i*y i)) = τ-∑ i, w i*x i*y i := by
  simp only [mul_add,sum_add_distrib,← sum_mul,mass,one_mul,← mul_assoc]
  ring

end TopicsLean.Staggered
