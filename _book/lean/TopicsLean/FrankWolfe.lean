import TopicsLean.DonorBound

namespace TopicsLean.Placebo
open Finset
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def ridgeLoss (d : J → I → ℝ) (v : J → ℝ) (r : ℝ) (w : I → ℝ) :=
  loss d v w + ∑ i, r*(w i)^2

def ridgeGrad (d : J → I → ℝ) (v : J → ℝ) (r : ℝ) (w : I → ℝ) (i : I) :=
  grad d v w i + 2*r*w i

theorem ridgeGap (d : J → I → ℝ) (v : J → ℝ) (r : ℝ) (w u : I → ℝ)
    (positive : ∀ j, 0 ≤ v j) (hu : u ∈ stdSimplex ℝ I)
    (m : ℝ) (lower : ∀ i, m ≤ ridgeGrad d v r w i) :
    ridgeLoss d v r w - ridgeLoss d v r u + (∑ i, r*(w i-u i)^2) ≤
      (∑ i, w i*ridgeGrad d v r w i)-m := by
  have b : m ≤ ∑ i, u i*ridgeGrad d v r w i := by
    calc
      m = ∑ i, u i*m := by rw [← sum_mul,hu.2,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lower i) (hu.1 i)
  have e : (∑ i, r*(w i)^2) - (∑ i, r*(u i)^2) + (∑ i, r*(w i-u i)^2) =
      (∑ i, w i*(2*r*w i))-(∑ i, u i*(2*r*w i)) := by
    rw [← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [ridgeLoss,ridgeGrad,mul_add,sum_add_distrib] at b ⊢
  linarith [tangentLoss d v w u positive]

theorem along (d : J → I → ℝ) (v : J → ℝ) (r : ℝ) (w h : I → ℝ) (a : ℝ) :
    ridgeLoss d v r (fun i => w i+a*h i) =
      ridgeLoss d v r w + a*(∑ i, h i*ridgeGrad d v r w i) + a^2*ridgeLoss d v r h := by
  have q (c x y : ℝ) : c*(x+a*y)^2 = c*x^2+a*(2*c*x*y)+a^2*(c*y^2) := by ring
  have s (j : J) : (∑ i, (w i+a*h i)*d j i) =
      (∑ i, w i*d j i)+a*(∑ i, h i*d j i) := by simp [add_mul,mul_sum,sum_add_distrib,mul_assoc]
  have b : (∑ i, h i*ridgeGrad d v r w i) = (∑ i, h i*grad d v w i) +
      ∑ i, 2*r*w i*h i := by simp [ridgeGrad,mul_add,sum_add_distrib,mul_comm]
  rw [b,dotGrad]
  simp only [ridgeLoss,loss,s,q,sum_add_distrib,← mul_sum]
  ring

/-- Exact line search from the current vector toward the selected vertex.
    The linear coefficient is minus b and the quadratic coefficient is a. -/
theorem lineSearch (a b t : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (ht : t ≤ 1) :
    let m := min 1 (b/(2*a))
    m ∈ Set.Icc (0:ℝ) 1 ∧ a*m^2-b*m ≤ a*t^2-b*t := by
  intro m
  refine ⟨⟨le_min zero_le_one (by positivity),min_le_left _ _⟩,?_⟩
  unfold m
  rcases le_total 1 (b/(2*a)) with h|h
  · rw [min_eq_left h]
    have k := (le_div_iff₀ (by positivity)).mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr ht),
      mul_nonneg ha.le (sq_nonneg (1-t))]
  · rw [min_eq_right h]
    have e (x : ℝ) (hx : 2*a*x=b) : a*x^2-b*x ≤ a*t^2-b*t := by
      rw [← hx]
      nlinarith [mul_nonneg ha.le (sq_nonneg (x-t))]
    exact e _ (mul_div_cancel₀ b (by positivity))

theorem toward [DecidableEq I] (w g : I → ℝ) (k : I)
    (hw : w ∈ stdSimplex ℝ I) (lowest : ∀ i, g k ≤ g i) :
    let h := fun i => (if k=i then (1:ℝ) else 0)-w i
    (∑ i, h i*g i) = g k - ∑ i, w i*g i ∧ (∑ i, h i*g i) ≤ 0 := by
  intro h
  have a : (∑ i, h i*g i) = g k - ∑ i, w i*g i := by
    simp [h,sub_mul,sum_sub_distrib,ite_mul]
  rw [a]
  refine ⟨rfl, sub_nonpos.mpr ?_⟩
  calc
    g k = ∑ i, w i*g k := by rw [← sum_mul,hw.2,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lowest i) (hw.1 i)
end
end TopicsLean.Placebo
