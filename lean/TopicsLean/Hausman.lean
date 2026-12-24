import Mathlib

open Matrix
open scoped Matrix
namespace TopicsLean.Hausman

variable {K : Type*} [Fintype K] [DecidableEq K]

noncomputable def wald (r : K → ℝ) (V : Matrix K K ℝ) := r ⬝ᵥ (V⁻¹ *ᵥ r)

/-- The change of coordinates must be applied to both the differences
    and their covariance. -/
theorem transform (r : K → ℝ) (V L : Matrix K K ℝ) (h : IsUnit L.det) :
    wald (L *ᵥ r) (L*V*Lᵀ) = wald r V := by
  rw [wald,wald,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
      mulVec_mulVec, Matrix.mul_assoc,Matrix.mul_assoc,
      nonsing_inv_mul _ h, Matrix.mul_one,← mulVec_mulVec,
      dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_transpose _ h),one_mulVec,dotProduct_comm]

/-- U,V are within and adjusted between precisions. The restricted
    common-slope normal equation combines both blocks. -/
theorem relation (U V : Matrix K K ℝ) (b c r : K → ℝ)
    (hg : IsUnit (U+V).det)
    (normal : (U+V) *ᵥ r = U *ᵥ b + V *ᵥ c) :
    r-b = ((U+V)⁻¹ * V) *ᵥ (c-b) := by
  have h : (U+V) *ᵥ (r-b) = V *ᵥ (c-b) := by
    rw [mulVec_sub,normal,add_mulVec,mulVec_sub]
    abel
  rw [← mulVec_mulVec,← h,mulVec_mulVec,nonsing_inv_mul _ hg,one_mulVec]

/-- Under the common covariance model, the difference of covariance
    matrices equals the transformed covariance of the contextual slope. -/
theorem gap (U V : Matrix K K ℝ) (hu : IsUnit U.det) (hv : IsUnit V.det)
    (hg : IsUnit (U+V).det) (su : Uᵀ = U) (sv : Vᵀ = V) :
    let L := (U+V)⁻¹ * V
    L * (U⁻¹+V⁻¹) * Lᵀ = U⁻¹ - (U+V)⁻¹ := by
  intro L
  have left : L * (U⁻¹+V⁻¹) = U⁻¹ := by
    rw [show L = (U+V)⁻¹ * V from rfl,Matrix.mul_assoc,
      Matrix.mul_add,mul_nonsing_inv _ hv]
    have e : V * U⁻¹ + 1 = (U+V)*U⁻¹ := by
      rw [Matrix.add_mul,mul_nonsing_inv _ hu,add_comm]
    rw [e,← Matrix.mul_assoc,nonsing_inv_mul _ hg,Matrix.one_mul]
  rw [left,show L = (U+V)⁻¹ * V from rfl,transpose_mul,transpose_nonsing_inv,
    transpose_add,su,sv]
  have e : U⁻¹ * V = U⁻¹ * (U+V) - 1 := by
    rw [Matrix.mul_add,nonsing_inv_mul _ hu]
    abel
  rw [← Matrix.mul_assoc,e,Matrix.sub_mul,Matrix.mul_assoc,mul_nonsing_inv _ hg,
    Matrix.mul_one,Matrix.one_mul]

theorem nonsingular (U V : Matrix K K ℝ) (hu : IsUnit U.det) (hv : IsUnit V.det)
    (hg : IsUnit (U+V).det) :
    IsUnit (U⁻¹+V⁻¹).det ∧ IsUnit (U⁻¹-(U+V)⁻¹).det := by
  have a : U⁻¹ + V⁻¹ = U⁻¹ * (U+V) * V⁻¹ := by
    rw [Matrix.mul_add,nonsing_inv_mul _ hu,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_assoc,mul_nonsing_inv _ hv,Matrix.mul_one,add_comm]
  have b : U⁻¹-(U+V)⁻¹ = U⁻¹ * V * (U+V)⁻¹ := by
    have e : U⁻¹ * V = U⁻¹ * (U+V) - 1 := by
      rw [Matrix.mul_add,nonsing_inv_mul _ hu]
      abel
    rw [e,Matrix.sub_mul,Matrix.mul_assoc,mul_nonsing_inv _ hg,Matrix.mul_one,Matrix.one_mul]
  rw [a,b,det_mul,det_mul,det_mul,det_mul]
  exact ⟨((isUnit_nonsing_inv_det _ hu).mul hg).mul (isUnit_nonsing_inv_det _ hv),
    ((isUnit_nonsing_inv_det _ hu).mul hv).mul (isUnit_nonsing_inv_det _ hg)⟩

theorem equivalent (U V : Matrix K K ℝ) (b c r : K → ℝ)
    (hu : IsUnit U.det) (hv : IsUnit V.det) (hg : IsUnit (U+V).det)
    (su : Uᵀ = U) (sv : Vᵀ = V)
    (normal : (U+V) *ᵥ r = U *ᵥ b + V *ᵥ c) :
    wald (r-b) (U⁻¹ - (U+V)⁻¹) = wald (c-b) (U⁻¹ + V⁻¹) := by
  rw [relation U V b c r hg normal,← gap U V hu hv hg su sv]
  apply transform
  rw [det_mul]
  exact (isUnit_nonsing_inv_det _ hg).mul hv

end TopicsLean.Hausman
