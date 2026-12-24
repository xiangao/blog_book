import TopicsLean.Targets
import TopicsLean.WageInfluence

namespace TopicsLean.Forest
open Finset
noncomputable section

theorem contrasts (x z e a : ℝ) :
    (1+x+1+x*1+a+e)-(1+x+0+x*0+a+e) = 1+x ∧
    (1+max x 0*1+a+e)-(1+max x 0*0+a+e) = max x 0 ∧
    (1+Real.log (x^2)*1+min z 0+a+e)-(1+Real.log (x^2)*0+min z 0+a+e) =
      Real.log (x^2) := by
  constructor
  · ring
  constructor <;> ring

theorem assigned {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → ℝ) (p : ℝ) (hp : 0 < p) :
    (∫ x, p*f x ∂μ)/p = ∫ x, f x ∂μ := by
  rw [MeasureTheory.integral_const_mul,mul_div_cancel_left₀ _ hp.ne']

theorem scoreForm (w y m e f : ℝ) (binary : w = 0 ∨ w = 1) (lo : 0 < e) (hi : e < 1) :
    f + (w-e)/(e*(1-e))*(y-m-(w-e)*f) =
      Targets.score w e y y (m+(1-e)*f) (m-e*f) := by
  unfold Targets.score
  rcases binary with rfl|rfl <;> field_simp [lo.ne',(sub_pos.mpr hi).ne'] <;> ring

theorem treated {I : Type*} [Fintype I] (w y m f e : I → ℝ) :
    let b := fun i => m i-e i*f i
    let a := fun i => m i+(1-e i)*f i
    let u := fun i => (1-w i)*e i/(1-e i)
    let T := ∑ i, w i
    let C := ∑ i, u i
    (∑ i, w i*f i)/T + (∑ i, (w i*(y i-a i)/T-u i*(y i-b i)/C)) =
      (∑ i, w i*(y i-b i))/T-(∑ i, u i*(y i-b i))/C := by
  intro b a u T C
  rw [sum_sub_distrib,← sum_div,← sum_div,← add_sub_assoc,← add_div,← sum_add_distrib]
  have z (i : I) : w i*f i+w i*(y i-a i) = w i*(y i-b i) := by dsimp [a,b];ring
  simp only [z]

theorem difference (T C t c : ℝ) (ht : 0 < t) (hc : 0 < c) :
    T/t-C/c = (T-C)/t ↔ C = 0 ∨ c = t := by
  rw [sub_div,sub_right_inj,div_eq_div_iff hc.ne' ht.ne',mul_eq_mul_left_iff]
  tauto

open WageInfluence
theorem joint (T C t c U V u v : ℝ) (ht : 0 < t) (hc : 0 < c) :
    HasDerivAt (fun s => ratio T t U u s - ratio C c V v s)
      ((U-u*(T/t))/t - (V-v*(C/c))/c) 0 :=
  (slope T t U u ht).sub (slope C c V v hc)

/-- Two equally sized clusters. Opposite fitted and correction deviations
    cancel in the joint score, yet both separate sums of squares are positive. -/
theorem separateVariance (x : ℝ) (hx : x ≠ 0) :
    (x + -x)^2 + (-x+x)^2 < x^2+(-x)^2 + 2*((-x)^2+x^2) := by
  nlinarith [sq_pos_of_ne_zero hx]

/-- All controls have positive conditional probability at every fixed
    training size. Neither contrast coefficient affects the fitted values. -/
theorem emptyArm (n : ℕ) (p : ℝ) (h : p < 1) :
    0 < (1-p)^n ∧ ∀ (x : Fin n → ℝ) (a b c d c' d' : ℝ),
      (fun i => a+b*x i+(0:ℝ)*(c+d*x i)) =
      (fun i => a+b*x i+(0:ℝ)*(c'+d'*x i)) := by
  exact ⟨pow_pos (sub_pos.mpr h) _,by intros;simp⟩

/-- Fair random assignment alone does not remove bias in a score
    with an estimated propensity and an incorrect outcome fit. -/
theorem randomizedScore :
    Targets.score (1/2) (3/4) 1 0 0 0 = 2/3 ∧ (2/3:ℝ) ≠ 1 := by
  norm_num [Targets.score]

/-- The same estimate in one realization is compatible with any mean.
    Use the second value on the complementary event of a fair coin. -/
theorem oneDraw (estimate mean : ℝ) :
    (estimate + (2*mean-estimate))/2 = mean := by ring

end
end TopicsLean.Forest
