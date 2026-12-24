import TopicsLean.SensitivityFit

namespace TopicsLean.Benchmark
open SensitivityFit Real Matrix
open scoped Matrix

/-- r is the correlation before adding the conditioning variable.
    a and b are the two correlations with that variable. -/
noncomputable def partialSq (r a b : ℝ) := (r-a*b)^2/((1-a^2)*(1-b^2))

theorem project {N : Type*} [Fintype N] (x y z : N → ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1) :
    (remove x y ⬝ᵥ remove x z)^2 /
        ((remove x y ⬝ᵥ remove x y)*(remove x z ⬝ᵥ remove x z)) =
      partialSq (y ⬝ᵥ z) (x ⬝ᵥ y) (x ⬝ᵥ z) := by
  have h : 0 < x ⬝ᵥ x := by rw [hx];norm_num
  rw [cross x y z h,variance x y h,variance x z h,hx,hy,hz]
  simp [partialSq]

/-- After X minus the benchmark B, denote cor(D,B) by a and
    cor(D,Z) by z. The zero argument assumes cor(B,Z)=0 there. -/
theorem treatment (a z k : ℝ) (ratio : z^2 = k*a^2) :
    partialSq z a 0 = k*(a^2/(1-a^2)) ∧
    partialSq 0 a z = k*a^4/((1-k*a^2)*(1-a^2)) := by
  simp only [partialSq,mul_zero,sub_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_one,zero_sub,neg_sq,mul_pow,ratio]
  constructor
  · ring
  · rw [mul_comm (1-k*a^2)]
    ring

/-- u and v are outcome correlations with B and Z after treatment.
    h is their conditional correlation after treatment. -/
theorem outcome (u v h k : ℝ) (hu : u^2 < 1) (hh : h^2 < 1)
    (hk : 0 ≤ k) (ratio : v^2 ≤ k*u^2) :
    partialSq v u h ≤ ((sqrt k + sqrt (h^2))/sqrt (1-h^2))^2 * (u^2/(1-u^2)) := by
  have hv : |v| ≤ sqrt k*|u| := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,sq_sqrt hk,sq_abs]
    exact ratio
  have b : |v-u*h| ≤ (sqrt k+|h|)*|u| := by
    apply (abs_sub _ _).trans
    rw [abs_mul,add_mul,mul_comm |h|]
    exact add_le_add_right hv _
  rw [partialSq,sqrt_sq_eq_abs,div_pow,sq_sqrt (sub_nonneg.mpr hh.le),div_mul_div_comm,
    mul_comm (1-h^2)]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hh.le))
  simpa only [sq_abs,mul_pow] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr b

theorem sharp (u v h k : ℝ) (hh : h^2 < 1) (ratio : v^2 = k*u^2)
    (hk : 0 ≤ k) (opposed : v*(u*h) ≤ 0) :
    partialSq v u h = ((sqrt k + sqrt (h^2))/sqrt (1-h^2))^2 * (u^2/(1-u^2)) := by
  have e : v*(u*h) = -(sqrt k * sqrt (h^2) * u^2) := by
    rw [← neg_eq_iff_eq_neg]
    have s : 0 ≤ -(v*(u*h)) := by linarith
    rw [← sq_eq_sq₀ s (by positivity),neg_sq,mul_pow,mul_pow,mul_pow,mul_pow,
      sq_sqrt (sq_nonneg _),ratio]
    rw [sq_sqrt hk]; ring
  rw [partialSq,div_pow,sq_sqrt (sub_nonneg.mpr hh.le),div_mul_div_comm,mul_comm (1-h^2)]
  congr 1
  rw [sub_sq,mul_assoc 2 v (u*h),e,mul_pow,ratio,add_sq,sq_sqrt (sq_nonneg _),sq_sqrt hk]
  ring

/-- Equal benchmark multipliers alone do not determine adjusted
    strength. Correlations of one half are feasible, e.g. three
    standardized sums of a common and a distinct orthogonal direction. -/
theorem dependence :
    partialSq (1/2) (1/2) 0 = 1/3 ∧ partialSq (1/2) (1/2) (1/2) = 1/9 := by
  norm_num [partialSq]

end TopicsLean.Benchmark
