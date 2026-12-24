import Mathlib

namespace TopicsLean.Regime
open Finset

variable {I L : Type*} [Fintype I] [Fintype L]

/-- Chapter 30. Within the group taking the first action, partition
    rows by the observed intermediate history. -/
noncomputable def cell [DecidableEq L] (x : I → L) (w : I → ℝ) (l : L) :=
  ∑ i, if x i = l then w i else 0

theorem partition [DecidableEq L] (x : I → L) (w : I → ℝ) :
    ∑ l, cell x w l = ∑ i, w i := by
  unfold cell
  rw [sum_comm]
  simp

/-- q is the full population mass, w the submass taking a₀, v
    the submass taking both actions. y is the potential outcome,
    z observed. First and second exchangeability are in means.
    Require treatment support only for reachable histories. -/
theorem identify [DecidableEq L] (x : I → L) (q w v y z : I → ℝ)
    (hw : 0 < ∑ i, w i)
    (first : ∑ i, w i*y i = (∑ i, w i)*(∑ i, q i*y i))
    (second : ∀ l, cell x (fun i => w i*y i) l * cell x v l =
      cell x (fun i => v i*y i) l * cell x w l)
    (consist : ∀ i, v i ≠ 0 → z i = y i)
    (support : ∀ l, cell x w l ≠ 0 → 0 < cell x v l)
    (empty : ∀ l, cell x w l = 0 → cell x (fun i => w i*y i) l = 0) :
    ∑ i, q i*y i =
      ∑ l, (cell x w l / ∑ i, w i)*(cell x (fun i => v i*z i) l / cell x v l) := by
  have same : (fun i => v i*z i) = (fun i => v i*y i) := by
    funext i
    by_cases h : v i=0
    · simp [h]
    rw [consist i h]
  rw [same,← mul_right_inj' hw.ne',← first,← partition x (fun i => w i*y i),mul_sum]
  apply sum_congr rfl
  intro l _
  by_cases h : cell x w l = 0
  · rw [empty l h,h];simp
  have hv := support l h
  field_simp
  linear_combination (∑ i, w i) * second l

/-- Push the history mass forward or integrate the continuation
    regression backward. No parametric link assumptions. -/
theorem backward (q : I → ℝ) (k : I → L → ℝ) (m : I → L → ℝ) :
    (∑ i, q i*(∑ l, k i l*m i l)) = ∑ x : I × L, q x.1*k x.1 x.2*m x.1 x.2 := by
  rw [Fintype.sum_prod_type]
  simp only [mul_sum,mul_assoc]

/-- Apply the same backward rule to an additional transition. -/
theorem recurse {J : Type*} [Fintype J] (q : I → ℝ) (k : I → L → ℝ)
    (g : I → L → J → ℝ) (m : I → L → J → ℝ) :
    (∑ i, q i*(∑ l, k i l*(∑ j, g i l j*m i l j))) =
    ∑ x : I × L × J, q x.1*k x.1 x.2.1*g x.1 x.2.1 x.2.2*m x.1 x.2.1 x.2.2 := by
  simp only [Fintype.sum_prod_type,mul_sum,mul_assoc]

noncomputable def avg (p m n : ℝ) := (1-p)*m+p*n

theorem simulation (p s m n : ℝ) :
    avg s m n-avg p m n = (s-p)*(n-m) := by unfold avg;ring

/-- Average Y under each second action, keeping the first action
    fixed. Standardization eliminates the treatment assignment law. -/
theorem standardized (p e₀ e₁ m n : ℝ) (hp : 0 < p) (hq : p < 1)
    (ha : 0 < e₀) (hb : 0 < e₁) :
    (1-p)*e₀*m/e₀+p*e₁*n/e₁ = avg p m n ∧
    0 < (1-p)*e₀+p*e₁ := by
  constructor
  · unfold avg;field_simp;ring
  · exact add_pos (mul_pos (sub_pos.mpr hq) ha) (mul_pos hp hb)

/-- The noiseless example gives no effect of the second action.
    Restricting to the actual followers gives different means. -/
theorem exampleMeans :
    avg (1/2) 60 210 = 135 ∧ avg (3/4) 240 120 = 150 ∧
    ((12000:ℝ)*120+4000*240)/(12000+4000) = 150 ∧
    ((9000:ℝ)*120+1000*240)/(9000+1000) -
      (6000*60+2000*210)/(6000+2000) = 34.5 := by
  norm_num [avg]

end TopicsLean.Regime
