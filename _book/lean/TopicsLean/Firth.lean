import TopicsLean.Rare
import TopicsLean.BernoulliFit

namespace TopicsLean.Firth
open Finset Real Logit LogOdds BernoulliFit Rare
noncomputable section
variable {I : Type*} [Fintype I]

def det (x z : I → ℝ) :=
  (∑ i, density (z i)) * (∑ i, density (z i)*x i^2) -
  (∑ i, density (z i)*x i)^2

def penalized (x y z : I → ℝ) := log (det x z)/2 - objective y z

theorem pairs (x z : I → ℝ) :
    det x z = ∑ i, ∑ j, density (z i)*density (z j)*(x i-x j)^2 / 2 := by
  let w := fun i => density (z i)
  have e (i j) : w i*w j*(x i-x j)^2/2 =
      (w i*x i^2)*w j/2+w i*(w j*x j^2)/2-(w i*x i)*(w j*x j) := by ring
  change det x z = ∑ i, ∑ j, w i*w j*(x i-x j)^2/2
  simp only [e,sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum,← sum_mul]
  unfold w det
  ring

theorem rank (x z : I → ℝ) (h : ∃ i j, x i ≠ x j) : 0 < det x z := by
  rw [pairs]
  obtain ⟨i,j,ne⟩ := h
  have l (i j : I) := mul_nonneg (mul_nonneg (positive (z i)).le (positive (z j)).le)
    (sq_nonneg (x i-x j))
  refine sum_pos' (fun k _ => sum_nonneg fun s _ => div_nonneg (l k s) (by norm_num))
    ⟨i,mem_univ _,sum_pos' (fun s _ => div_nonneg (l i s) (by norm_num)) ?_⟩
  exact ⟨j,mem_univ _,half_pos (mul_pos (mul_pos (positive _) (positive _))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))⟩

def leverage (x z : I → ℝ) (i : I) :=
  density (z i)*((∑ j, density (z j)*x j^2)-2*(∑ j, density (z j)*x j)*x i+
    (∑ j, density (z j))*x i^2)/det x z

theorem trace (x z : I → ℝ) (h : ∃ i j, x i ≠ x j) :
    ∑ i, leverage x z i = 2 := by
  unfold leverage
  rw [← sum_div,div_eq_iff (rank x z h).ne']
  simp_rw [mul_add,mul_sub,mul_left_comm (density (z _)) (2 * _),
    mul_left_comm (density (z _)) (∑ j, density (z j))]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum]
  unfold det
  ring

theorem adjusted (x z d : I → ℝ) (h : ∃ i j, x i ≠ x j) :
    HasDerivAt (fun t => log (det x (fun i => z i+t*d i))/2)
      (∑ i, d i*leverage x z i*(1/2-prob (z i))) 0 := by
  let W (i : I) (t : ℝ) := density (z i+t*d i)
  let v (i : I) := density (z i)*(1-2*prob (z i))*d i
  have dw (i) : HasDerivAt (W i) (v i) 0 := by
    simpa [W,v,curve,Function.comp_def] using (densityDerivative (z i+0*d i)).comp 0
      (((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (z i))
  have a : HasDerivAt (fun t => ∑ i, W i t) (∑ i, v i) 0 :=
    HasDerivAt.sum fun i _ => dw i
  have b : HasDerivAt (fun t => ∑ i, W i t*x i) (∑ i, v i*x i) 0 :=
    HasDerivAt.sum fun i _ => (dw i).mul_const _
  have c : HasDerivAt (fun t => ∑ i, W i t*x i^2) (∑ i, v i*x i^2) 0 :=
    HasDerivAt.sum fun i _ => (dw i).mul_const _
  have g := logDetScore _ _ _ _ _ _ a b c (by simpa [W,det] using rank x z h)
  have r := leverageScore (density ∘ z) (prob ∘ z) x d (∑ i, density (z i))
    (∑ i, density (z i)*x i) (∑ i, density (z i)*x i^2)
  simp only [Function.comp_apply] at r
  simp only [W,zero_mul,add_zero,v] at g
  rw [r] at g
  exact g

theorem score (x y z d : I → ℝ) (h : ∃ i j, x i ≠ x j) :
    HasDerivAt (fun t => penalized x y (fun i => z i+t*d i))
      (∑ i, d i*(y i-prob (z i)+leverage x z i*(1/2-prob (z i)))) 0 := by
  have a := (adjusted x z d h).sub (directional y z d 0)
  simp only [zero_mul,add_zero,← sum_sub_distrib] at a
  convert a using 1
  apply sum_congr rfl
  intros
  ring

end
end TopicsLean.Firth
