import TopicsLean.Bartik

namespace TopicsLean.Bartik
open Finset
variable {L K : Type*} [Fintype L] [Fintype K]

/-- Equation 2 for arithmetic growth in a fixed list of industries.
    The denominator of each weight precedes the growth interval. -/
theorem growth (before after : K → ℝ) (pos : ∀ k, before k ≠ 0)
    (total : ∑ k, before k ≠ 0) :
    ((∑ k, after k) - ∑ k, before k)/(∑ k, before k) =
      ∑ k, (before k/(∑ j, before j))*((after k-before k)/before k) := by
  rw [← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun k _ => by field_simp [pos k]; ring

theorem wrongDate :
    let old : Fin 2 → ℝ := ![1,1]
    let now : Fin 2 → ℝ := ![2,1]
    ((∑ k, now k)-(∑ k, old k))/(∑ k, old k) = 1/2 ∧
    (∑ k, (now k/(∑ j, now j))*((now k-old k)/old k)) = 2/3 := by
  norm_num [Fin.sum_univ_succ]

theorem splitGrowth (s g localRate : K → ℝ) :
    (∑ k, s k * localRate k) = (∑ k, s k * g k) +
      ∑ k, s k * (localRate k - g k) := by
  simp [mul_sub,sum_sub_distrib]

theorem two (z a b : ℝ) : z*a + (1-z)*b = b + (a-b)*z := by ring

theorem twoMoment (z r : L → ℝ) (a b : ℝ) (ctr : ∑ i, r i = 0) :
    (∑ i, (z i*a + (1-z i)*b)*r i) = (a-b)*∑ i, z i*r i := by
  simp only [two,add_mul,mul_assoc,sum_add_distrib,← mul_sum,ctr,mul_zero,zero_add]

theorem sameRatio (z x y : L → ℝ) (a b : ℝ)
    (cx : ∑ i, x i = 0) (cy : ∑ i, y i = 0)
    (diff : a ≠ b) (rank : ∑ i, z i*x i ≠ 0) :
    (∑ i, (z i*a + (1-z i)*b)*y i)/(∑ i, (z i*a + (1-z i)*b)*x i) =
      (∑ i, z i*y i)/(∑ i, z i*x i) := by
  rw [twoMoment z y a b cy,twoMoment z x a b cx]
  field_simp [sub_ne_zero.mpr diff]
  ring

theorem noVariation (z x : L → ℝ) (a : ℝ) (cx : ∑ i, x i = 0) :
    (∑ i, (z i*a + (1-z i)*a)*x i) = 0 := by rw [twoMoment z x a a cx,sub_self,zero_mul]

/-- Initial shares 1 and 0, shocks 1 and 0. A persistent endowment
    determines the shares and enters the wage error in both regions.
    The instrument is relevant but the IV slope exceeds the target. -/
theorem persistent (β : ℝ) :
    let z : Fin 2 → ℝ := ![1,0]
    let x := fun i => z i - 1/2
    let u := fun i => 2*z i - 1
    (∑ i, x i) = 0 ∧ (∑ i, u i) = 0 ∧
    (∑ i, z i*x i) = 1/2 ∧
    (∑ i, z i*(β*x i + u i))/(∑ i, z i*x i) = β + 2 := by
  norm_num [Fin.sum_univ_succ]
  ring

/-- One restriction on the first-stage moments per date. -/
theorem restriction (s : L → K → ℝ) (x : L → ℝ)
    (shares : ∀ i, ∑ k, s i k = 1) (cx : ∑ i, x i = 0) :
    (∑ k, ∑ i, s i k*x i) = 0 := by
  rw [sum_comm]
  simp only [← sum_mul,shares,one_mul,cx]

theorem weightRestriction (g f : K → ℝ) (D : ℝ) (ne : ∀ k, g k ≠ 0)
    (zero : ∑ k, f k = 0) : (∑ k, (g k*f k/D)/g k) = 0 := by
  calc
    _ = ∑ k, f k/D := sum_congr rfl fun k _ => by rw [div_right_comm,mul_div_cancel_left₀ _ (ne k)]
    _ = 0 := by rw [← sum_div,zero,zero_div]

end TopicsLean.Bartik
