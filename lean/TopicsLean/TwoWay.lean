import TopicsLean.Panel

namespace TopicsLean.TwoWay
open TopicsLean.Panel Finset

variable {I T : Type*} [Fintype I] [Fintype T]

/-- Chapter 8. With the same dates for all units, every unit has the
    same mean for a given date indicator. -/
theorem dateMean [DecidableEq T] (t : T) :
    avg (fun s => if s=t then (1:ℝ) else 0) = 1/Fintype.card T := by
  simp [avg]

theorem commonTiming (d : I → ℝ) (p : T → ℝ) (i : I) (t : T) :
    avg (fun s => d i*p s) = d i*avg p ∧
    avg (fun j => d j*p t) = avg d*p t := by
  unfold avg
  rw [← sum_mul, ← mul_sum]
  constructor <;> ring

theorem didResidual (d p dbar pbar : ℝ) :
    d*p - d*pbar - dbar*p + dbar*pbar = (d-dbar)*(p-pbar) := by ring

/-- The double-demeaned column has both zero row and zero column sums.
    Thus subtracting the two sets of means and adding the grand mean
    projects out all additive unit and date indicators. -/
theorem balanced [Nonempty I] [Nonempty T] (x : I → T → ℝ) :
    let u := fun i => avg (x i)
    let v := fun t => avg (fun i => x i t)
    let r := fun i t => x i t-u i-v t+avg u
    (∀ i, ∑ t, r i t = 0) ∧ (∀ t, ∑ i, r i t = 0) ∧
    (∀ a : I → ℝ, ∀ b : T → ℝ, ∑ i, ∑ t, r i t*(a i+b t) = 0) := by
  intro u v r
  have grand : avg u = avg v := by
    unfold u v avg
    rw [← sum_div,← sum_div,sum_comm]
    ring
  have row (i) : ∑ t, r i t = 0 := by
    have h (t) : r i t = (x i t - avg (x i)) - (v t - avg v) := by
      unfold r
      rw [grand]
      dsimp only [u]
      ring
    simp only [h,sum_sub_distrib (f := fun t => x i t - avg (x i))]
    rw [centered,centered,sub_self]
  have col (t) : ∑ i, r i t = 0 := by
    have h (i) : r i t = (x i t - v t) - (u i - avg u) := by unfold r; ring
    simp_rw [h]
    rw [sum_sub_distrib,centered (fun i => x i t),centered,sub_self]
  refine ⟨row,col,?_⟩
  intro a b
  simp only [mul_add,sum_add_distrib]
  rw [sum_comm (f := fun i t => r i t*b t)]
  simp [← sum_mul,row,col]

/-- General FWL certificate. Any specification with this same
    partialled column r gives the same scalar slope. The two score
    conditions are the normal equations tested against x and x-r. -/
theorem commonSlope (x r y c : I → ℝ) (b : ℝ)
    (proj : ∑ i, r i*(x i-r i) = 0)
    (orth : ∑ i, r i*c i = 0)
    (score : ∑ i, x i*(y i-c i-b*x i) = 0)
    (nuisance : ∑ i, (x i-r i)*(y i-c i-b*x i) = 0)
    (rank : ∑ i, r i^2 ≠ 0) :
    b = (∑ i, r i*y i)/(∑ i, r i^2) := by
  simp only [sub_mul,sum_sub_distrib,score,zero_sub,neg_eq_zero] at nuisance
  have pr : ∑ i, r i*x i = ∑ i, r i^2 := by
    simpa only [mul_sub,← sq,sum_sub_distrib,sub_eq_zero] using proj
  have go (i) : r i*(b*x i) = b*(r i*x i) := by ring
  simp only [mul_sub, go, sum_sub_distrib, ← mul_sum, pr,orth,sub_zero] at nuisance
  exact (eq_div_iff rank).mpr (sub_eq_zero.mp nuisance).symm

/-- Rows A1,A2,A3,B1,B2. The third date has frequencies 1/3 and 0.
    Its outcome indicator is itself a date dummy. -/
theorem unbalanced :
    let x : Fin 5 → ℝ := ![0,1,0,1,1]
    let y : Fin 5 → ℝ := ![0,0,1,0,0]
    let u : Fin 5 → ℝ := ![1/3,1/3,1/3,1,1]
    let v : Fin 5 → ℝ := ![1/2,1,0,1/2,1]
    let r := fun i => x i - (-(3/10) + (4/5)*v i + (7/10)*u i)
    let s : Fin 5 → ℝ := ![-1/4,1/4,0,1/4,-1/4]
    (∑ i, r i) = 0 ∧ (∑ i, r i*u i) = 0 ∧ (∑ i, r i*v i) = 0 ∧
    (∑ i, r i*y i)/(∑ i, r i^2) = 1/4 ∧
    (∑ i, s i*y i) = 0 ∧ (∑ i, s i*(x i-s i)) = 0 ∧
    (∑ i, s i^2) = 1/4 := by
  norm_num [Fin.sum_univ_succ]


/-- Normal equations for the five-row regression on 1, x, u and v,
    with u = unit mean and v = time mean. -/
def meansScore (a b c d : ℝ) : Prop :=
  let e₁ := 0 - (a + c/3 + d/2)
  let e₂ := 0 - (a + b + c/3 + d)
  let e₃ := 1 - (a + c/3)
  let e₄ := 0 - (a + b + c + d/2)
  let e₅ := 0 - (a + b + c + d)
  e₁+e₂+e₃+e₄+e₅ = 0 ∧ e₂+e₄+e₅ = 0 ∧
  (e₁+e₂+e₃)/3+e₄+e₅ = 0 ∧ (e₁+e₄)/2+e₂+e₅ = 0

/-- Normal equations for 1, x, unit B and dates 2,3. -/
def dummyScore (a b c d f : ℝ) : Prop :=
  let e₁ := -a
  let e₂ := -(a+b+d)
  let e₃ := 1-(a+f)
  let e₄ := -(a+b+c)
  let e₅ := -(a+b+c+d)
  e₁+e₂+e₃+e₄+e₅ = 0 ∧ e₂+e₄+e₅ = 0 ∧
  e₄+e₅ = 0 ∧ e₂+e₅ = 0 ∧ e₃ = 0

theorem unequalSlopes :
    meansScore (7/8) (1/4) (-3/8) (-1) ∧ dummyScore 0 0 0 0 1 ∧
    (∀ a b c d, meansScore a b c d → b = 1/4) ∧
    (∀ a b c d f, dummyScore a b c d f → b = 0) := by
  refine ⟨by norm_num [meansScore],by norm_num [dummyScore],?_,?_⟩
  · rintro a b c d ⟨h₁,h₂,h₃,h₄⟩
    linarith
  · rintro a b c d f ⟨h₁,h₂,h₃,h₄,h₅⟩
    linarith

/-- More than two factors. P j averages over a factor level and m is
    the constant grand mean vector. If each factor's averaging leaves
    its own means intact and averages the other means back to m, the
    residual x - m - ∑ (P j x - m) averages to zero in every factor.
    This sufficient condition need only hold on the regressors. -/
theorem factors {K V : Type*} [Fintype K] [AddCommGroup V] [Module ℝ V]
    (P : K → V →ₗ[ℝ] V) (x m : V)
    (hm : ∀ j, P j m = m)
    (own : ∀ j, P j (P j x) = P j x)
    (cross : ∀ j k, j ≠ k → P j (P k x) = m) (j : K) :
    P j (x - m - ∑ k, (P k x - m)) = 0 := by
  rw [map_sub,map_sub,map_sum,hm,Finset.sum_eq_single j]
  · rw [map_sub,own,hm,sub_self]
  · intro k _ ne
    rw [map_sub,cross j k ne.symm,hm,sub_self]
  · simp

/-- No single-period DiD contrast is needed. In a balanced panel the
    residual of a product is orthogonal to all unit and date controls,
    including time-invariant moderators and their treatment interactions. -/
theorem didOrthogonal [Nonempty I] [Nonempty T]
    (d : I → ℝ) (p : T → ℝ) (a : I → ℝ) (b : T → ℝ) :
    ∑ i, ∑ t, (d i - avg d)*(p t - avg p)*(a i+b t) = 0 := by
  have h (i) (t) : (d i - avg d)*(p t - avg p)*(a i+b t) =
      (d i - avg d)*a i*(p t - avg p)+(d i - avg d)*((p t - avg p)*b t) := by ring
  simp only [h,sum_add_distrib,← mul_sum,centered,mul_zero,sum_const_zero,
             ← sum_mul,zero_mul,zero_add]

end TopicsLean.TwoWay
