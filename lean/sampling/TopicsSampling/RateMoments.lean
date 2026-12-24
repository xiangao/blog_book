module
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal Nat
namespace TopicsSampling.Exposure
noncomputable section

def mass (r : ℝ≥0) (k : ℕ) : ℝ := exp (-r)*r^k/(k)!

theorem recurrence (r : ℝ≥0) (k : ℕ) :
    mass r (k+1) * (k+1:ℝ) = r*mass r k := by
  have h : (0:ℝ) < (k)! := by exact_mod_cast Nat.factorial_pos k
  unfold mass
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem first (r : ℝ≥0) :
    HasSum (fun k : ℕ => mass r k*k) (r:ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one,recurrence]
  have h := (hasSum_one_poissonMeasure r).mul_left (r:ℝ)
  rw [mul_one] at h
  exact h

theorem second (r : ℝ≥0) :
    HasSum (fun k : ℕ => mass r k*(k:ℝ)^2) ((r:ℝ)^2+r) := by
  rw [← hasSum_nat_add_iff' 1]
  have e (k : ℕ) : mass r (k+1)*((k:ℝ)+1)^2 =
      r*(mass r k*k+mass r k) := by
    rw [sq,← mul_assoc,recurrence]
    ring
  simp only [sum_range_one,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
    sub_zero,Nat.cast_add,Nat.cast_one,e]
  rw [show (r:ℝ)^2+r = r*((r:ℝ)+1) by ring]
  exact ((first r).add (hasSum_one_poissonMeasure r)).mul_left (r:ℝ)

theorem poisson (r : ℝ≥0) :
    (∫ k, (k:ℝ) ∂poissonMeasure r) = r ∧ Var[fun k : ℕ => (k:ℝ);poissonMeasure r] = r := by
  have m : (∫ k, (k:ℝ) ∂poissonMeasure r) = r := by
    rw [integral_poissonMeasure]
    exact (first r).tsum_eq
  have i : MemLp (fun k : ℕ => (k:ℝ)) 2 (poissonMeasure r) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop),integrable_poissonMeasure_iff]
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
    exact (second r).summable
  have s : (∫ k, (k:ℝ)^2 ∂poissonMeasure r) = (r:ℝ)^2+r := by
    rw [integral_poissonMeasure]
    exact (second r).tsum_eq
  refine ⟨m,?_⟩
  rw [variance_eq_sub i,m]
  simp only [Pi.pow_apply,s]
  ring

theorem rate (r : ℝ≥0) (t : ℝ) :
    (∫ k, (k:ℝ)/t ∂poissonMeasure r) = r/t ∧
    Var[fun k : ℕ => (k:ℝ)/t;poissonMeasure r] = r/t^2 := by
  rw [integral_div,(poisson r).1]
  simp_rw [div_eq_mul_inv]
  rw [variance_mul_const,(poisson r).2]
  simp [inv_pow]

theorem fractional (r : ℝ≥0) (t : ℝ) (hr : 0 < r) (ht : 1 < t) :
    0 < (poissonMeasure r).real {1} ∧ ¬ ∃ k : ℕ, 1/t = (k:ℝ) := by
  refine ⟨poissonMeasure_real_singleton_pos 1 hr,?_⟩
  rintro ⟨k,e⟩
  have a : 0 < (k:ℝ) := e ▸ one_div_pos.mpr (by linarith : 0 < t)
  have b : (k:ℝ) < 1 := by rw [← e]; exact (div_lt_one (by linarith)).mpr ht
  have p : 0 < k := by exact_mod_cast a
  have q : k < 1 := by exact_mod_cast b
  omega

end
end TopicsSampling.Exposure
