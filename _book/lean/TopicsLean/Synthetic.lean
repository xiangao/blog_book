import Mathlib

namespace TopicsLean.Synthetic
open Finset
variable {I T : Type*} [Fintype I] [Fintype T]

/-- Chapters 19 and 22. The SDiD path adds the pre-period gap to
    the donor series. A zero vector of time weights includes SC. -/
theorem offset (w l : T → ℝ) (y x : T → ℝ) (mass : ∑ t, w t = 1) :
    let b := ∑ t, l t*(y t-x t)
    (∑ t, w t*(y t-(x t+b))) = (∑ t, w t*(y t-x t))-b := by
  intro b
  simp only [← sub_sub,mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul]

/-- Add a level to the treated path, holding both sets of weights
    fixed. A normalized pre-period contrast cancels the level. -/
theorem level (w l g : T → ℝ) (b : ℝ) (mass : ∑ t, w t = 1) :
    (∑ t, w t*(g t+b)) - (∑ t, l t*(g t+b)) =
    ((∑ t, w t*g t)-(∑ t, l t*g t)) + (1-∑ t, l t)*b := by
  simp only [mul_add,sum_add_distrib,← sum_mul,mass]
  ring

/-- Change units first, then time weights. Intermediate comparisons
    depend on the order. -/
theorem change (w l m g h : T → ℝ) :
    ((∑ t, (w t-m t)*h t)-(∑ t, (w t-l t)*g t)) =
    (∑ t, (w t-l t)*(h t-g t)) + ∑ t, (l t-m t)*h t := by
  rw [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun t _ => by ring

/-- Failure of the untreated trend restriction enters additively. -/
theorem bias (w l g τ : T → ℝ) :
    (∑ t, w t*(g t+τ t)) - ∑ t, l t*g t =
      (∑ t, w t*τ t) + ∑ t, (w t-l t)*g t := by
  simp only [mul_add,sub_mul,sum_add_distrib,sum_sub_distrib]
  ring

/-- A two-date scalar smoothing update. Even if the treated measurement
    is absent, a later donor innovation changes an earlier estimate. -/
theorem smoother (m g k a y δ : ℝ) :
    let step := fun x => m+g*((a*m+k*(x-a*m))-a*m)
    step (y+δ)-step y = g*k*δ := by
  dsimp
  ring

theorem signalVariance {J : Type*} [Fintype J] (q : I → ℝ) (h : J → ℝ)
    (x : I → J → ℝ) (u : I → ℝ) (orth : ∑ i, q i*dotProduct h (x i)*u i = 0) :
    (∑ i, q i*(dotProduct h (x i)+u i)^2) =
      (∑ j, ∑ k, h j*(∑ i, q i*x i j*x i k)*h k) + ∑ i, q i*u i^2 := by
  have each (i : I) : q i*(dotProduct h (x i)+u i)^2 =
      (∑ j, ∑ k, h j*(q i*x i j*x i k)*h k) +
      2*(q i*dotProduct h (x i)*u i) + q i*u i^2 := by
    have sqr : q i*(dotProduct h (x i))^2 = ∑ j, ∑ k, h j*(q i*x i j*x i k)*h k := by
      rw [sq,dotProduct,sum_mul,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [← sqr]; ring
  simp only [each,sum_add_distrib,← mul_sum,orth,mul_zero,add_zero]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [mul_sum,sum_mul]

/-- At an optimum, every feasible linear perturbation has zero score.
    No rank assumption is needed here. -/
theorem directional (w r z : I → T → ℝ)
    (opt : ∀ b : ℝ, (∑ i, ∑ t, w i t*(r i t)^2) ≤
      ∑ i, ∑ t, w i t*(r i t-b*z i t)^2) :
    ∑ i, ∑ t, w i t*z i t*r i t = 0 := by
  let S := ∑ i, ∑ t, w i t*z i t*r i t
  let H := ∑ i, ∑ t, w i t*(z i t)^2
  have inc (b : ℝ) : 0 ≤ b^2*H-2*b*S := by
    have eq (i : I) (t : T) : w i t*(r i t-b*z i t)^2 =
        w i t*(r i t)^2 + (b^2*(w i t*(z i t)^2)-2*b*(w i t*z i t*r i t)) := by ring
    have h := opt b
    simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum] at h
    exact le_of_add_le_add_left (a:=∑ i, ∑ t, w i t*(r i t)^2) (by rw [add_zero]; exact h)
  change S = 0
  by_cases hh : 0 < H
  · have h : 0 ≤ -S^2/H := by
      convert inc (S/H) using 1
      field_simp
      ring
    nlinarith [(le_div_iff₀ hh).mp h]
  · nlinarith [inc S,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg S) (le_of_not_gt hh)]

noncomputable def loss (u : I → ℝ) (v : T → ℝ) (D : I → ℝ) (P : T → ℝ)
    (Y : I → T → ℝ) (a : I → ℝ) (b : T → ℝ) (τ κ : ℝ) :=
  ∑ i, ∑ t, u i*v t*(Y i t-κ*a i-b t-τ*D i*P t)^2

/-- Chapter 22. D and P are group and post indicators. Each unit
    group and each time block has total weight one. Set κ=1 for
    SDiD (including uniform DiD), κ=0 for SC without unit effects.
    The signed product contrast is a feasible perturbation of the
    original objective, even with zero-weight dates and units. -/
theorem weightedFit (u D : I → ℝ) (v P : T → ℝ)
    (Y : I → T → ℝ) (a : I → ℝ) (b : T → ℝ) (τ κ : ℝ)
    (unitMass : ∑ i, u i*(2*D i-1) = 0)
    (treated : ∑ i, u i*(2*D i-1)*D i = 1)
    (timeMass : κ*(∑ t, v t*((1+κ)*P t-κ)) = 0)
    (post : ∑ t, v t*((1+κ)*P t-κ)*P t = 1)
    (opt : ∀ a' b' τ', loss u v D P Y a b τ κ ≤ loss u v D P Y a' b' τ' κ) :
    τ = ∑ i, ∑ t, (u i*(2*D i-1))*(v t*((1+κ)*P t-κ))*Y i t := by
  let d := fun i => 2*D i-1
  let p := fun t => (1+κ)*P t-κ
  let r := fun i t => Y i t-κ*a i-b t-τ*D i*P t
  have score := directional (fun i t => u i*v t) r (fun i t => d i*p t) (by
    intro c
    have h := opt (fun i => a i-2*c*D i) (fun t => b t-c*p t) (τ+2*c*(1+κ))
    refine h.trans_eq ?_
    refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
    dsimp [r,d,p]
    ring)
  have eq (i : I) (t : T) :
      u i*v t*(d i*p t)*r i t =
       u i*d i*(v t*p t)*Y i t -
       u i*d i*a i*(κ*(v t*p t)) -
       u i*d i*(v t*p t*b t) -
       τ*(u i*d i*D i*(v t*p t*P t)) := by unfold r; ring
  have tm : κ*(∑ t, v t*p t) = 0 := timeMass
  have pm : (∑ t, v t*p t*P t) = 1 := post
  have um : (∑ i, u i*d i) = 0 := unitMass
  have dm : (∑ i, u i*d i*D i) = 1 := treated
  simp only [eq,sum_sub_distrib,← mul_sum,tm,pm,mul_zero,mul_one,
    sum_const_zero,sub_zero,← sum_mul,um,dm,zero_mul] at score
  exact (sub_eq_zero.mp score).symm

end TopicsLean.Synthetic
