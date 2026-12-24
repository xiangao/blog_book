module
public import TopicsSampling.WageTest

@[expose] public section
open Finset
namespace TopicsSampling.Exposure
noncomputable section

theorem secondGroup (i j : ℕ) :
    (i ≤ 2 ∧ j+1 ≤ 3) ↔ i+3*j ∈ ({0,1,2,3,4,5,6,7,8} : Finset ℕ) ∧ i ≤ 2 := by
  simp only [mem_insert,mem_singleton]
  omega

theorem decode (i j : ℕ) (h : i ≤ 2) :
    (i+3*j)%3 = i ∧ (i+3*j)/3 = j := by omega

theorem interaction (a b c d γ : ℝ) (u : b-a = γ+(d-c)) :
    (b-d)-(a-c) = γ := by linarith

variable {I : Type*} [Fintype I]

theorem reference (p r : I → ℝ) (h : ∑ i, p i = 1) (z : ∑ i, p i*r i = 0) (a b : ℝ) :
    ∑ i, p i*(r i+1+a/2+b/10) = 1+a/2+b/10 := by
  simp only [mul_add,mul_one,sum_add_distrib,← sum_mul,h,z]
  ring

/-- Given covariates and independent assignments, each possible identity
    of the sole treated neighbor gives one disjoint event. -/
theorem oneNeighbor [DecidableEq I] (p : I → ℝ) (h : ∀ i, p i < 1) (g : Finset I) :
    (∑ i ∈ g, p i * ∏ j ∈ univ.erase i, (1-p j)) =
      (∏ j, (1-p j)) * ∑ i ∈ g, p i/(1-p i) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_prod_erase _ (fun j => 1-p j) (mem_univ i)]
  field_simp [(sub_pos.mpr (h i)).ne']

theorem positive [DecidableEq I] (p : I → ℝ) (h : ∀ i, 0 < p i ∧ p i < 1) (g : Finset I) :
    0 < ∏ i, if i ∈ g then p i else 1-p i := by
  apply prod_pos
  intro i _
  split
  · exact (h i).1
  · exact sub_pos.mpr (h i).2

/-- z1,z0 are the two conditional exposure distributions. r1,r0
    are selection errors in the conditional means at fixed exposure. -/
theorem omitted (z1 z0 m1 m0 r1 r0 : I → ℝ) :
    (∑ i, z1 i*(m1 i+r1 i)) - (∑ i, z0 i*(m0 i+r0 i)) =
      (∑ i, z1 i*(m1 i-m0 i)) + (∑ i, (z1 i-z0 i)*m0 i) +
      (∑ i, (z1 i*r1 i-z0 i*r0 i)) := by
  simp only [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Center outcomes on the donor mean. A is the original sum of squares,
    T and Q the sum and sum of squares of independent uniform draws
    used for padding. N is the requested number of matches. -/
theorem padding (p T Q : I → ℝ) (A k N : ℝ)
    (h : ∑ i, p i = 1)
    (t : ∑ i, p i*T i^2 = (N-k)*A/k)
    (q : ∑ i, p i*Q i = (N-k)*A/k) :
    (∑ i, p i*((A+Q i-T i^2/N)/(N-1))) =
      (A+(N-k)*A/k-((N-k)*A/k)/N)/(N-1) := by
  simp only [← mul_div_assoc,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    ← sum_mul,← sum_div,h,t,q,one_mul]

theorem twoDonors (A : ℝ) :
    (A+(50-2)*A/2-((50-2)*A/2)/50)/(50-1) = 613/1225 * A := by ring

end
end TopicsSampling.Exposure
