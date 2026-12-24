module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
open MeasureTheory Matrix Real
namespace TopicsSampling.Multilevel
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def energy (A : Matrix I I ℝ) (u : I → ℝ) := u ⬝ᵥ (A *ᵥ u)

theorem positive {A : Matrix I I ℝ} (h : A.PosDef) (u : I → ℝ) (hu : u ≠ 0) :
    0 < energy A u := by
  simpa [energy] using h.dotProduct_mulVec_pos hu

theorem exchange {A : Matrix I I ℝ} (h : A.PosDef) (u v : I → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  have a := h.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at a
  rw [dotProduct_mulVec,← mulVec_transpose,a,dotProduct_comm]

/-- Complete the square in the GLS residual. The coefficients can
    include an intercept, a trend or any finite fixed design. -/
theorem split {A : Matrix I I ℝ} (h : A.PosDef) (X : Matrix I J ℝ)
    {e : I → ℝ} (normal : Xᵀ *ᵥ (A *ᵥ e) = 0) (u : J → ℝ) :
    energy A (e-X *ᵥ u) = energy A e + energy (Xᵀ*A*X) u := by
  have cross : (X *ᵥ u) ⬝ᵥ (A *ᵥ e) = 0 := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,normal,zero_dotProduct]
  have eq : energy (Xᵀ*A*X) u = energy A (X *ᵥ u) := by
    unfold energy
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec u,
      ← mulVec_transpose,transpose_transpose]
  rw [eq]
  unfold energy
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,exchange h e (X *ᵥ u),
    cross,sub_zero,zero_sub,sub_neg_eq_add]

variable [DecidableEq J]

theorem solve {A : Matrix I I ℝ} {X : Matrix I J ℝ}
    (rank : (Xᵀ*A*X).PosDef) (y : I → ℝ) :
    let b := (Xᵀ*A*X)⁻¹ *ᵥ (Xᵀ *ᵥ (A *ᵥ y))
    Xᵀ *ᵥ (A *ᵥ (y-X *ᵥ b)) = 0 := by
  intro b
  rw [mulVec_sub,mulVec_sub,mulVec_mulVec (X *ᵥ b),mulVec_mulVec]
  have e : (Xᵀ*A*X) *ᵥ b = Xᵀ *ᵥ (A *ᵥ y) := by
    unfold b
    rw [mulVec_mulVec _ (Xᵀ*A*X),mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr rank.det_pos.ne'),
      one_mulVec]
  rw [mulVec_mulVec b,e,← mulVec_mulVec,sub_self]

omit [DecidableEq J] in
theorem strict {A : Matrix I I ℝ} (h : A.PosDef) {X : Matrix I J ℝ} (rank : (Xᵀ*A*X).PosDef)
    {e : I → ℝ} (normal : Xᵀ *ᵥ (A *ᵥ e) = 0) {u : J → ℝ} (ne : u ≠ 0) :
    energy A e < energy A (e-X *ᵥ u) := by
  rw [split h X normal]
  exact lt_add_of_pos_right _ (positive rank u ne)

/-- The intercept-only REML adjustment. A is inverse marginal
    covariance, e is the residual at the GLS solution, x the fixed column
    and b its estimated coefficient. L includes the ML normalizer. -/
theorem intercept {A : Matrix I I ℝ} (h : A.PosDef) {e x : I → ℝ}
    (normal : x ⬝ᵥ (A *ᵥ e) = 0) (L b : ℝ) (hx : x ≠ 0) :
    log (∫ t : ℝ, exp (L-energy A (e-(t-b) • x)/2)) =
      L-energy A e/2+(log (2*π)-log (energy A x))/2 := by
  have q := positive h x hx
  have id (t : ℝ) : exp (L-energy A (e-(t-b) • x)/2) =
      exp (L-energy A e/2) * exp (-(energy A x/2)*(t-b)^2) := by
    rw [← exp_add]
    unfold energy
    rw [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,exchange h e x,normal]
    simp only [smul_eq_mul]
    congr 1
    ring
  simp_rw [id]
  rw [integral_const_mul,integral_sub_right_eq_self (fun t : ℝ => exp (-(energy A x/2)*t^2)),
    integral_gaussian,show π/(energy A x/2) = 2*π/energy A x by ring,
    log_mul (by positivity) (by positivity),log_exp,log_sqrt (by positivity),
    log_div (by positivity) q.ne']

omit [DecidableEq J] in
/-- A proposed variance-component step u and fixed-effect step v.
    Minimizing over v subtracts the nonnegative cross-information term. -/
theorem profile {D : Matrix I I ℝ} (h : D.PosDef) (B : Matrix I J ℝ) (C : Matrix J J ℝ)
    (u : J → ℝ) (v z : I → ℝ) (sol : D *ᵥ z = B *ᵥ u) :
    energy D v + 2*v ⬝ᵥ (B *ᵥ u) + energy C u =
      energy D (v+z) + (energy C u-energy D z) := by
  unfold energy
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,exchange h z v,sol]
  ring

variable [DecidableEq I]

theorem dual {D : Matrix I I ℝ} (h : D.PosDef) (b x : I → ℝ) :
    2*x ⬝ᵥ b - energy D x ≤ energy D⁻¹ b := by
  let y := D⁻¹ *ᵥ b
  have sol : D *ᵥ y = b := by
    unfold y
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),one_mulVec]
  have e : 0 ≤ energy D (x-y) := by
    by_cases a : x-y=0
    · simp [a,energy]
    · exact (positive h _ a).le
  unfold energy at *
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,exchange h y x,
    sol,dotProduct_comm y b] at e
  change _ ≤ b ⬝ᵥ y
  linarith

theorem inverseOrder {D C : Matrix I I ℝ} (h : D.PosDef) (k : C.PosDef)
    (le : ∀ u, energy D u ≤ energy C u) (b : I → ℝ) :
    energy C⁻¹ b ≤ energy D⁻¹ b := by
  let y := C⁻¹ *ᵥ b
  have a := dual h b y
  have t := le y
  have s : C *ᵥ y = b := by
    unfold y
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr k.det_pos.ne'),one_mulVec]
  unfold energy at *
  rw [s] at t
  change b ⬝ᵥ y ≤ _
  rw [dotProduct_comm b y]
  linarith

theorem adjust {n p q : ℝ} (n0 : 0 < n) (hp : p < n) (hq : 0 ≤ q) :
    √((n/(n-p))*q) = √(n/(n-p))*√q ∧
    (√((n/(n-p))*q))^2 * (n-p) = n*q := by
  have a : 0 < n-p := sub_pos.mpr hp
  rw [sq_sqrt (by positivity)]
  exact ⟨sqrt_mul (by positivity) _,by field_simp⟩

end
end TopicsSampling.Multilevel
