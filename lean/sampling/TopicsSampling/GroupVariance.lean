module
public import TopicsSampling.FoldVariance

@[expose] public section
open Finset
namespace TopicsSampling.Groups
noncomputable section

variable {I K : Type*} [Fintype I] [Fintype K]

/-- q_{ki} is the mass of observation i in group k. This allows
    uneven group sizes. g is the group mean, m the overall mean. -/
theorem decomp (q : K → I → ℝ) (z : I → ℝ) (g p : K → ℝ) (m : ℝ)
    (mass : ∀ k, ∑ i, q k i = p k)
    (center : ∀ k, ∑ i, q k i*(z i-g k) = 0) :
    (∑ k, ∑ i, q k i*(z i-m)^2) =
      (∑ k, ∑ i, q k i*(z i-g k)^2) + ∑ k, p k*(g k-m)^2 := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have e (i : I) : q k i*(z i-m)^2 = q k i*(z i-g k)^2 +
      q k i*(z i-g k)*(2*(g k-m)) + q k i*(g k-m)^2 := by ring
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,mass,center,zero_mul,add_zero]

theorem overall (q : K → I → ℝ) (z : I → ℝ) (g p : K → ℝ) (m n : ℝ)
    (mass : ∀ k, ∑ i, q k i = p k) (hp : ∀ k, 0 < p k)
    (center : ∀ k, ∑ i, q k i*(z i-g k) = 0) :
    let se2 := fun k => (∑ i, q k i*(z i-g k)^2)/n/(p k)^2
    (∑ k, ∑ i, q k i*(z i-m)^2)/n =
      (∑ k, (p k)^2*se2 k) + (∑ k, p k*(g k-m)^2)/n := by
  intro se2
  rw [decomp q z g p m mass center,add_div,sum_div]
  congr 1
  exact sum_congr rfl fun k _ => (mul_div_cancel₀ _ (pow_ne_zero 2 (hp k).ne')).symm

/-- The structural equation score and the residualized score agree
    when g is reconstructed at the candidate slope, not held fixed. -/
theorem structural (d y l m t : ℝ) :
    (y-d*t-(l-t*m))*(d-m) = (d-m)*(y-l-t*(d-m)) := by ring

theorem derivatives (p m : ℝ) :
    -(p*(1-m)+(1-p)*0) = -(p*(1-m)^2+(1-p)*(0-m)^2) ↔ m=0 ∨ m=p := by
  rw [← sub_eq_zero,show -(p*(1-m)+(1-p)*0) - -(p*(1-m)^2+(1-p)*(0-m)^2)
    = m*(m-p) by ring,mul_eq_zero,sub_eq_zero]

/-- Equality of point estimates alone cannot give the variance of
    a paired difference. At the same marginal variances, either extreme
    is possible. -/
theorem paired (p u v : I → ℝ) :
    (∑ i, p i*(u i-v i)^2) =
      (∑ i, p i*u i^2)+(∑ i, p i*v i^2)-2*∑ i, p i*u i*v i := by
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem twoErrors :
    let p := fun _ : Bool => (1:ℝ)/2
    let u := fun i : Bool => if i then (1:ℝ) else -1
    (∑ i, p i*u i^2) = 1 ∧ (∑ i, p i*(-u i)^2) = 1 ∧
    (∑ i, p i*(u i-u i)^2) = 0 ∧ (∑ i, p i*(u i- -u i)^2) = 4 := by
  norm_num [Fintype.sum_bool]

end
end TopicsSampling.Groups
