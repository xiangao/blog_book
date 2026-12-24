module
public import TopicsSampling.FoldVariance

@[expose] public section
open Finset
namespace TopicsSampling.BinaryPenalty
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Each standardized covariate has RMS at most one. Its absolute
    sample covariance with a binary outcome is at most one half. -/
theorem threshold (d x : I → ℝ) (p : ℝ) (bin : ∀ i, d i = 0 ∨ d i = 1)
    (mean : ∑ i, d i = Fintype.card I * p)
    (unit : ∑ i, x i ^ 2 ≤ (Fintype.card I:ℝ)) :
    |∑ i, (d i-p)*x i| ≤ (Fintype.card I:ℝ)/2 := by
  let n := (Fintype.card I:ℝ)
  have a (i : I) : (d i-p)^2 = d i*(1-2*p)+p^2 := by
    rcases bin i with h|h <;> rw [h] <;> ring
  have b : (∑ i, (d i-p)^2) ≤ n/4 := by
    simp_rw [a]
    rw [sum_add_distrib,← sum_mul,mean,sum_const,card_univ,nsmul_eq_mul]
    unfold n
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)) (sq_nonneg (p-1/2))]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => d i-p) x
  have e := h.trans (mul_le_mul b unit (by positivity) (by unfold n; positivity))
  change _ ≤ n/2
  rw [← sq_le_sq₀ (abs_nonneg _) (by unfold n; positivity),sq_abs]
  linarith

def signal (x : J → I → ℝ) (b : J → ℝ) (a : ℝ) (i : I) :=
  a + ∑ j, b j*x j i

/-- Objective multiplied by n. The intercept is unpenalized. -/
def loss (d : I → ℝ) (x : J → I → ℝ) (b : J → ℝ) (a lam : ℝ) :=
  (∑ i, (d i-signal x b a i)^2)/2 + Fintype.card I*lam*∑ j, |b j|

theorem lower (d : I → ℝ) (x : J → I → ℝ) (b : J → ℝ) (a p lam : ℝ)
    (bin : ∀ i, d i = 0 ∨ d i = 1) (mean : ∑ i, d i = Fintype.card I * p)
    (unit : ∀ j, ∑ i, x j i ^ 2 ≤ (Fintype.card I:ℝ)) :
    loss d x 0 p lam + (∑ i, (signal x b a i-p)^2)/2 +
      Fintype.card I*(lam-1/2)*∑ j, |b j| ≤ loss d x b a lam := by
  let n := (Fintype.card I:ℝ)
  have c : (∑ i, (d i-p)*(signal x b a i-p)) ≤ n/2*∑ j, |b j| := by
    have z : ∑ i, (d i-p) = 0 := by
      rw [sum_sub_distrib,mean,sum_const,card_univ,nsmul_eq_mul,sub_self]
    unfold signal
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,z,
      zero_mul,zero_add,sub_zero]
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    have h := threshold d (x j) p bin mean (unit j)
    simp_rw [show ∀ i, (d i-p)*(b j*x j i) = (d i-p)*x j i*b j by intro i; ring]
    rw [← sum_mul]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
  have s (i : I) : (d i-signal x b a i)^2 =
      (d i-p)^2+(signal x b a i-p)^2-2*((d i-p)*(signal x b a i-p)) := by ring
  unfold loss
  simp only [show signal x 0 p = fun _ => p by funext i; simp [signal],
    Pi.zero_apply,abs_zero,sum_const_zero,mul_zero,add_zero,s,sum_sub_distrib,
    sum_add_distrib,← mul_sum]
  unfold n at c
  linarith only [c]

theorem unique [Nonempty I] (d : I → ℝ) (x : J → I → ℝ) (b : J → ℝ) (a p lam : ℝ)
    (bin : ∀ i, d i = 0 ∨ d i = 1) (mean : ∑ i, d i = Fintype.card I * p)
    (unit : ∀ j, ∑ i, x j i ^ 2 ≤ (Fintype.card I:ℝ)) (h : 1/2 < lam)
    (opt : loss d x b a lam ≤ loss d x 0 p lam) :
    b = 0 ∧ a = p := by
  have e := lower d x b a p lam bin mean unit
  have v : 0 ≤ (∑ i, (signal x b a i-p)^2)/2 := by positivity
  have f : 0 < (Fintype.card I:ℝ)*(lam-1/2) := mul_pos (by positivity) (sub_pos.mpr h)
  have q : ∑ j, |b j| ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [e,opt,v]) f
  have z := sum_eq_zero_iff_of_nonneg (s:=univ) (fun j _ => abs_nonneg (b j))
  have w : b = 0 := funext fun j => abs_eq_zero.mp
    (z.mp (le_antisymm q (by positivity)) j (mem_univ _))
  subst b
  simp [signal] at e
  have a₀ : 0 ≤ (Fintype.card I:ℝ)*(a-p)^2 := by positivity
  have a₁ : (Fintype.card I:ℝ)*(a-p)^2 = 0 := by linarith
  exact ⟨rfl,sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp a₁).resolve_left (by positivity)))⟩

end
end TopicsSampling.BinaryPenalty
