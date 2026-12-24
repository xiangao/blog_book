module
public import TopicsSampling.WageTest

@[expose] public section
open Finset
namespace TopicsSampling.Campaign
noncomputable section

variable {A I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype A] [DecidableEq A]

/-- Each arm total is divided by its assigned count. Given the training
    allocation, the remaining assignment is a uniform permutation.
    Below r is the joint moment on one row and s on distinct rows. -/
def same (n k : ℝ) (a b : A) := if a=b then 1/(n*k) else 0
def other (n k : ℝ) (a b : A) :=
  if a=b then (k-1)/(n*(n-1)*k) else 1/(n*(n-1))

omit [Fintype A] in
theorem pair (n k : ℝ) (hn : 1 < n) (hk : 0 < k) (a b : A) :
    same n k a b - other n k a b =
      ((if a=b then 1/k else 0) - 1/n)/(n-1) := by
  have m : 0 < n-1 := by linarith
  have h : 0 < n := by linarith
  unfold same other
  split_ifs <;> field_simp <;> ring

theorem cross (p : Ω → ℝ) (x y : I → ℝ) (w v : I → Ω → ℝ) (r s : ℝ)
    (zero : ∑ i, y i = 0)
    (joint : ∀ i j, ∑ u, p u*(w i u*v j u) = if i=j then r else s) :
    ∑ u, p u*((∑ i, x i*w i u)*(∑ i, y i*v i u)) = (r-s)*∑ i, x i*y i := by
  have e (u) : p u*((∑ i, x i*w i u)*(∑ i, y i*v i u)) =
      ∑ i, ∑ j, x i*y j*(p u*(w i u*v j u)) := by
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum,joint]
  have d (j) : x i*y j*(if i=j then r else s) =
      x i*s*y j+(if i=j then (r-s)*x i*y j else 0) := by split <;> ring
  simp_rw [d,sum_add_distrib,← mul_sum,zero]
  simp [mul_assoc]

/-- X contains the centered potential contributions, including the
    subtraction for the all-control rule. The left side is the second
    moment of the estimation error given the potential responses. -/
theorem exact (p : Ω → ℝ) (X : A → I → ℝ) (W : A → I → Ω → ℝ)
    (n : ℝ) (k : A → ℝ) (hn : 1 < n) (hk : ∀ a, 0 < k a)
    (z : ∀ a, ∑ i, X a i = 0)
    (joint : ∀ a b i j, ∑ u, p u*(W a i u*W b j u) =
      if i=j then same n (k a) a b else other n (k a) a b) :
    (∑ u, p u*(∑ a, ∑ i, X a i*W a i u)^2) =
      ((∑ a, (∑ i, X a i^2)/k a) - (∑ i, (∑ a, X a i)^2)/n)/(n-1) := by
  let T := fun a u => ∑ i, X a i*W a i u
  have ex (u) : p u*(∑ a, ∑ i, X a i*W a i u)^2 =
      ∑ a, ∑ b, p u*(T a u*T b u) := by
    simp only [T,← mul_sum,← sum_mul,sq]
  have sqx : ∑ i, (∑ a, X a i)^2 = ∑ a, ∑ b, ∑ i, X a i*X b i := by
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
  simp_rw [ex]
  rw [sum_comm,sqx,sum_div,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  unfold T
  simp_rw [fun b => cross p (X a) (X b) (W a) (W b) _ _ (z b) (joint a b),
    pair n (k a) hn (hk a),div_mul_eq_mul_div,sub_mul,← sum_div,sum_sub_distrib]
  simp [ite_mul,sq,div_eq_mul_inv,mul_comm,← mul_sum]

end
end TopicsSampling.Campaign
