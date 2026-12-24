module
public import TopicsSampling.MultilevelFit
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
open MeasureTheory Matrix Real
open scoped MatrixOrder
namespace TopicsSampling.Multilevel
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem factor {A : Matrix I I ℝ} (h : A.PosDef) :
    ∃ L : Matrix I I ℝ, L.det ≠ 0 ∧ Lᵀ*L = A := by
  let L := CFC.sqrt A
  have s : L.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have t := s.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at t
  have e : Lᵀ*L = A := by rw [t]; exact CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg
  refine ⟨L,?_,e⟩
  have p := h.det_pos
  rw [← e,det_mul,det_transpose] at p
  exact left_ne_zero_of_mul p.ne'

theorem whiten (L : Matrix I I ℝ) (x : I → ℝ) :
    energy (Lᵀ*L) x = ∑ i, (toLin' L x i)^2 := by
  unfold energy
  rw [← mulVec_mulVec,Matrix.dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  simp [dotProduct,sq]

/-- Integrate over ordinary Lebesgue measure on the row vector.
    L is an arbitrary whitening factor of the precision A. -/
theorem volumeFactor {A : Matrix I I ℝ} (h : A.PosDef) :
    (∫ x : I → ℝ, exp (-energy A x/2)) =
      exp (((Fintype.card I:ℝ)*log (2*π)-log A.det)/2) := by
  obtain ⟨L,d,e⟩ := factor h
  let f := fun x : I → ℝ => ∏ i, exp (-(1/2:ℝ)*(x i)^2)
  have a (x : I → ℝ) : exp (-energy A x/2) = f (toLin' L x) := by
    rw [← e,whiten,show ∀ z : ℝ, -z/2 = -(1/2)*z by intro z; ring,
      Finset.mul_sum,exp_sum]
  have m : Continuous f := by unfold f; fun_prop
  have b : (∫ x : I → ℝ, f x) = √(2*π)^Fintype.card I := by
    unfold f
    rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => exp (-(1/2:ℝ)*t^2)),
      integral_gaussian,show π/(1/2) = 2*π by ring]
  simp_rw [a]
  rw [← integral_map (toLin' L).continuous_of_finiteDimensional.aemeasurable
    m.aestronglyMeasurable, map_matrix_volume_pi_eq_smul_volume_pi d,
    integral_smul_measure,b,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]
  apply log_injOn_pos (by exact show 0 < _ by positivity) (exp_pos _)
  rw [log_exp,log_mul (by positivity) (by positivity),log_abs,log_inv,log_pow,
    log_sqrt (by positivity),← e,det_mul,det_transpose,log_mul d d]
  ring

/-- Include the determinant of the marginal covariance V. -/
def normalizer (V : Matrix I I ℝ) :=
  -((Fintype.card I:ℝ)*log (2*π)+log V.det)/2

theorem density {V : Matrix I I ℝ} (h : V.PosDef) (μ : I → ℝ) :
    (∫ y : I → ℝ, exp (normalizer V - energy V⁻¹ (y-μ)/2)) = 1 := by
  rw [integral_sub_right_eq_self (fun x : I → ℝ => exp (normalizer V - energy V⁻¹ x/2))]
  simp_rw [show ∀ a b : ℝ, exp (a-b/2) = exp a * exp (-b/2) by
    intro a b; rw [← exp_add]; congr 1; ring]
  rw [integral_const_mul,volumeFactor h.inv,← exp_add,det_nonsing_inv,Ring.inverse_eq_inv,log_inv]
  unfold normalizer
  rw [show ∀ a b : ℝ, -(a+b)/2+(a - -b)/2 = 0 by intro a b; ring,exp_zero]

/-- Integrate over all the fixed coefficients, with the same design
    for all candidate covariance parameters. This is the convention
    for the reported restricted log likelihood. -/
theorem restricted {V : Matrix I I ℝ} (h : V.PosDef) (X : Matrix I J ℝ)
    (rank : (Xᵀ*V⁻¹*X).PosDef) (y : I → ℝ) (b : J → ℝ)
    (normal : Xᵀ *ᵥ (V⁻¹ *ᵥ (y-X *ᵥ b)) = 0) :
    log (∫ u : J → ℝ, exp (normalizer V-energy V⁻¹ (y-X *ᵥ u)/2)) =
      -(((Fintype.card I:ℝ)-Fintype.card J)*log (2*π)+log V.det+
        log (Xᵀ*V⁻¹*X).det+energy V⁻¹ (y-X *ᵥ b))/2 := by
  have a (u : J → ℝ) :
      exp (normalizer V-energy V⁻¹ (y-X *ᵥ u)/2) =
        exp (normalizer V-energy V⁻¹ (y-X *ᵥ b)/2) *
        exp (-energy (Xᵀ*V⁻¹*X) (u-b)/2) := by
    have eq := split h.inv X normal (u-b)
    rw [mulVec_sub,show y-X *ᵥ b-(X *ᵥ u-X *ᵥ b) = y-X *ᵥ u by abel] at eq
    rw [← exp_add,eq]
    congr 1
    ring
  rw [funext a]
  rw [integral_const_mul,integral_sub_right_eq_self
    (fun x : J → ℝ => exp (-energy (Xᵀ*V⁻¹*X) x/2)),volumeFactor rank,← exp_add,log_exp]
  unfold normalizer
  ring

end
end TopicsSampling.Multilevel
