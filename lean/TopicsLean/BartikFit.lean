import TopicsLean.Bartik

namespace TopicsLean.Bartik
open Finset
variable {L K : Type*} [Fintype L] [Fintype K]

/-- For one period, move the centering from one variable to the other. -/
theorem center (x b : L → ℝ) :
    (∑ l, b l * (x l - (∑ i, x i)/Fintype.card L)) =
      ∑ l, (b l - (∑ i, b i)/Fintype.card L)*x l := by
  simp only [mul_sub,sub_mul,sum_sub_distrib,← sum_mul,← mul_sum]
  ring

theorem orthogonal (b : L → ℝ) (c : ℝ) (zero : ∑ l, b l = 0) :
    ∑ l, b l * c = 0 := by rw [← sum_mul,zero,zero_mul]

theorem normalEquation (B b x y : L → ℝ) (m a slope : ℝ)
    (centered : ∀ l, B l = b l + m) (cx : ∑ l, x l = 0) (cy : ∑ l, y l = 0)
    (cb : ∑ l, b l = 0) (rank : ∑ l, B l*x l ≠ 0) :
    (∑ l, b l*(y l-slope*x l-a)) = 0 ↔
       slope = (∑ l, B l*y l)/(∑ l, B l*x l) := by
  rw [eq_div_iff rank]
  simp only [centered,mul_sub,add_mul,sum_sub_distrib,sum_add_distrib,
    mul_left_comm (b _) slope,← mul_sum,← sum_mul,cb,cx,cy,mul_zero,zero_mul,sub_zero,add_zero]
  rw [sub_eq_zero,eq_comm]

/-- Error of the just-identified coefficient, with period intercepts. -/
theorem error {T : Type*} [Fintype T] (b x y e : L → ℝ)
    (t : L → T) (a : T → ℝ) (β : ℝ)
    (ctr : ∑ i, b i * a (t i) = 0)
    (model : ∀ i, y i = a (t i) + β * x i + e i)
    (rank : ∑ i, b i * x i ≠ 0) :
    (∑ i, b i*y i)/(∑ i, b i*x i) - β =
      (∑ i, b i*e i)/(∑ i, b i*x i) := by
  simp only [model,mul_add,sum_add_distrib,mul_left_comm (b _) β,← mul_sum,ctr,zero_add]
  rw [add_div,mul_div_cancel_right₀ _ rank,add_sub_cancel_left]

theorem energy (B b : L → ℝ) (m : ℝ)
    (ctr : ∑ l, b l = 0) (fit : ∀ l, B l = b l + m) :
    ∑ l, B l * b l = ∑ l, b l ^ 2 := by
  simp only [fit,add_mul,sum_add_distrib,← mul_sum,ctr,mul_zero,add_zero,sq]

/-- Reduced form uses the same decomposition with the instrument
    itself as regressor. -/
theorem reduced (s : L → K → ℝ) (g : K → ℝ) (b y : L → ℝ)
    (absorbed : ∑ l, (∑ k, s l k*g k)*b l = ∑ l, b l^2)
    (pos : 0 < ∑ l, b l^2) (each : ∀ k, ∑ l, s l k*b l ≠ 0) :
    (∑ l, (∑ k, s l k*g k)*y l)/(∑ l, b l^2) =
      ∑ k, (g k*(∑ l, s l k*b l)/(∑ l, b l^2))*((∑ l, s l k*y l)/(∑ l, s l k*b l)) := by
  rw [CausalEconometrics.ShiftShare.shockMoment] at absorbed
  rw [CausalEconometrics.ShiftShare.shockMoment,← absorbed]
  symm
  exact CausalEconometrics.ShiftShare.rotemberg g (fun k => ∑ l, s l k*y l) _ each (absorbed.trans_ne pos.ne')

theorem sensitivity [DecidableEq K] (a t : K → ℝ) (k : K) (δ : ℝ) :
    (∑ j, a j * (t j + if j=k then δ else 0)) - (∑ j, a j * t j) = a k * δ := by
  simp [mul_add,sum_add_distrib,mul_ite]

/-- Zero weight from a zero first stage need not mean zero contribution.
    The three share moments for each variable sum to zero. -/
theorem lostCell :
    let f : Fin 3 → ℝ := ![0,1,-1]
    let r : Fin 3 → ℝ := ![1,0,-1]
    let g : Fin 3 → ℝ := ![2,1,0]
    (∑ k, g k*f k) = 1 ∧ g 0*f 0 = 0 ∧ g 0*r 0 = 2 ∧
    (∑ k, g k*r k) = 2 ∧ (∑ k, g k*f k*(r k/f k)) = 0 := by
  norm_num [Fin.sum_univ_succ]

end TopicsLean.Bartik
