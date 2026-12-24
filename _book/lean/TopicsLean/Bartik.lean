import TopicsLean.Weights

namespace TopicsLean.Bartik
variable {K : Type*} [Fintype K]

/-- Chapter 20, before equation 7. The moment vector is r - b f.
    Each coordinate can index an industry and period together. -/
noncomputable def criterion (g r f : K → ℝ) (b : ℝ) : ℝ :=
  ∑ i, ∑ j, (r i - b*f i) * (g i*g j) * (r j - b*f j)

theorem outerProduct (g r f : K → ℝ) (b : ℝ) :
    criterion g r f b = (∑ k, g k*(r k - b*f k))^2 := by
  unfold criterion
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Aggregate relevance alone suffices for unique minimization. No
    individual share coefficient is used in this statement. -/
theorem uniqueFit (g r f : K → ℝ) (b : ℝ) (relevance : (∑ k, g k*f k) ≠ 0) :
    (∀ t, criterion g r f b ≤ criterion g r f t) ↔
      b = (∑ k, g k*r k)/(∑ k, g k*f k) := by
  have h (x : ℝ) : criterion g r f x = 0 ↔
      x = (∑ k, g k*r k)/(∑ k, g k*f k) := by
    rw [outerProduct, sq_eq_zero_iff, eq_div_iff relevance]
    simp_rw [mul_sub, mul_left_comm (g _) x, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sub_eq_zero, eq_comm]
  have nonneg (x : ℝ) : 0 ≤ criterion g r f x := by rw [outerProduct]; exact sq_nonneg _
  constructor
  · intro opt
    exact (h b).mp (le_antisymm ((opt _).trans_eq ((h _).mpr rfl)) (nonneg b))
  · intro eq t
    rw [(h b).mpr eq]
    exact nonneg t

/-- The same coefficient computed directly from regional residuals. -/
theorem regionalFit {L : Type*} [Fintype L] (s : L → K → ℝ) (g : K → ℝ)
    (x y : L → ℝ) (b : ℝ) (relevant : (∑ l, (∑ k, s l k*g k)*x l) ≠ 0) :
    (∀ t, criterion g (fun k => ∑ l, s l k*y l) (fun k => ∑ l, s l k*x l) b ≤
      criterion g (fun k => ∑ l, s l k*y l) (fun k => ∑ l, s l k*x l) t) ↔
      b = (∑ l, (∑ k, s l k*g k)*y l)/(∑ l, (∑ k, s l k*g k)*x l) := by
  rw [CausalEconometrics.ShiftShare.shockMoment] at relevant
  rw [CausalEconometrics.ShiftShare.shockMoment, CausalEconometrics.ShiftShare.shockMoment]
  exact uniqueFit _ _ _ _ relevant

end TopicsLean.Bartik

namespace TopicsLean.Bartik
open Finset
variable {K : Type*} [Fintype K]

/-- Chapter 20. Equivalence of the optimum and the weighted sum
    requires individual relevance in addition to aggregate relevance. -/
theorem optimalSum (g r f : K → ℝ) (b : ℝ)
    (relevance : (∑ k, g k*f k) ≠ 0) (each : ∀ k, f k ≠ 0) :
    (∀ t, criterion g r f b ≤ criterion g r f t) ↔
      b = ∑ k, (g k*f k/(∑ j, g j*f j))*(r k/f k) := by
  rw [uniqueFit _ _ _ _ relevance,
    CausalEconometrics.ShiftShare.rotemberg _ _ _ each relevance]

theorem divided (r f v : ℝ) (hf : f ≠ 0) (hv : v ≠ 0) :
    (r/v)/(f/v) = r/f := by field_simp

/-- With exhaustive shares a period-specific change of origin
    for the shocks is absorbed by the period intercept. -/
theorem rebase (s g : K → ℝ) (c : ℝ) (total : ∑ k, s k = 1) :
    (∑ k, s k * (g k-c)) = (∑ k, s k*g k)-c := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,total,one_mul]

theorem momentShift {T : Type*} [Fintype T] (g f : T → K → ℝ)
    (c : T → ℝ) (center : ∀ t, ∑ k, f t k = 0) :
    (∑ t, ∑ k, (g t k-c t)*f t k) = ∑ t, ∑ k, g t k*f t k := by
  simp only [sub_mul,sum_sub_distrib,← mul_sum,center,mul_zero,sum_const_zero,sub_zero]

theorem signFlip :
    let f : Fin 2 → ℝ := ![1,-1]
    let g : Fin 2 → ℝ := ![2,1]
    let w := fun (c : ℝ) (k : Fin 2) => (g k-c)*f k/(∑ j, (g j-c)*f j)
    w 0 1 = -1 ∧ w (3/2) 1 = 1/2 ∧ w 0 0 = 2 := by
  norm_num [Fin.sum_univ_succ]

/-- Delete a shock-share term from the instrument. Other terms stay
    fixed. This differs from changing one ratio with fixed weights. -/
theorem deletion (R F g r f : ℝ)
    (hf : f ≠ 0) (hF : F ≠ 0) (remain : F-g*f ≠ 0) :
    let a := g*f/F
    (R-g*r)/(F-g*f)-R/F = a*(R/F-r/f)/(1-a) := by
  intro a
  rw [show 1-a=(F-g*f)/F by unfold a; field_simp]
  unfold a
  field_simp
  ring

theorem fixedBias (w b : K → ℝ) (target : ℝ) (total : ∑ k, w k = 1) :
    (∑ k, w k*b k)-target = ∑ k, w k*(b k-target) := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,total,one_mul]

/-- Finite sampling law. Expectation of the product includes the
    covariance of the random loading and the cell estimate. -/
theorem expectedBias {Ω : Type*} [Fintype Ω] (q : Ω → ℝ)
    (w b : Ω → K → ℝ) (target : ℝ) (total : ∀ j, ∑ k, w j k = 1) :
    let W := fun k => ∑ j, q j*w j k
    (∑ j, q j*((∑ k, w j k*b j k)-target)) =
      ∑ k, (W k*(∑ j, q j*(b j k-target)) +
            ∑ j, q j*(w j k-W k)*(b j k-target)) := by
  intro W
  simp_rw [fixedBias _ _ _ (total _),mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem randomWeights :
    let w : Fin 2 → Fin 2 → ℝ := ![![1,0],![0,1]]
    let b : Fin 2 → Fin 2 → ℝ := ![![1,-1],![-1,1]]
    (∀ k, (b 0 k+b 1 k)/2=0) ∧
    (∑ j, ∑ k, w j k*b j k)/2=1 := by
  constructor
  · intro k
    fin_cases k <;> norm_num
  · norm_num [Fin.sum_univ_succ]

end TopicsLean.Bartik
