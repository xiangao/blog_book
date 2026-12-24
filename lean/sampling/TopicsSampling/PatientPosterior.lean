module
public import TopicsSampling.MultilevelNormal

@[expose] public section
open MeasureTheory Matrix Real
namespace TopicsSampling.Patient
open Multilevel
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- A block of measurements for a patient. Divide residuals and design
    times the random-effect Cholesky factor by the noise SD first. -/
def precision (B : Matrix I J ℝ) := 1+Bᵀ*B

def location (B : Matrix I J ℝ) (r : I → ℝ) := (precision B)⁻¹ *ᵥ (Bᵀ *ᵥ r)

omit [Fintype J] in
theorem positive (B : Matrix I J ℝ) : (precision B).PosDef := by
  apply PosDef.one.add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self B

theorem solve (B : Matrix I J ℝ) (r : I → ℝ) :
    precision B *ᵥ location B r = Bᵀ *ᵥ r := by
  rw [location,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (positive B).det_pos.ne'),one_mulVec]

theorem split (B : Matrix I J ℝ) (r : I → ℝ) (u : J → ℝ) :
    let m := location B r
    let e := r-B *ᵥ u
    e ⬝ᵥ e + u ⬝ᵥ u =
      r ⬝ᵥ r - m ⬝ᵥ (Bᵀ *ᵥ r) + energy (precision B) (u-m) := by
  intro m e
  have h : precision B *ᵥ m = Bᵀ *ᵥ r := solve B r
  have q : u ⬝ᵥ (precision B *ᵥ u) = u ⬝ᵥ u + (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
    rw [precision,add_mulVec,one_mulVec,dotProduct_add,← mulVec_mulVec,
      dotProduct_mulVec u,← mulVec_transpose,transpose_transpose]
  have w : u ⬝ᵥ (Bᵀ *ᵥ r) = (B *ᵥ u) ⬝ᵥ r := by
    rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  unfold e energy
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,sub_dotProduct,
    dotProduct_sub,dotProduct_sub,Multilevel.exchange (positive B) m u,h,q,w,
    dotProduct_comm r (B *ᵥ u)]
  ring

def joint (B : Matrix I J ℝ) (r : I → ℝ) (σ : ℝ) (u : J → ℝ) :=
  let e := r-B *ᵥ u
  exp (-(((Fintype.card I:ℝ)+Fintype.card J)*log (2*π)+
    2*Fintype.card I*log σ + e ⬝ᵥ e + u ⬝ᵥ u)/2)

def marginal (B : Matrix I J ℝ) (r : I → ℝ) (σ : ℝ) :=
  exp (-((Fintype.card I:ℝ)*(log (2*π)+2*log σ) + log (precision B).det +
    r ⬝ᵥ r - location B r ⬝ᵥ (Bᵀ *ᵥ r))/2)

def posterior (B : Matrix I J ℝ) (r : I → ℝ) (u : J → ℝ) :=
  exp (normalizer (precision B)⁻¹-energy (precision B) (u-location B r)/2)

theorem probability (B : Matrix I J ℝ) (r : I → ℝ) :
    (∫ u, posterior B r u) = 1 := by
  have h := density (positive B).inv (location B r)
  rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (positive B).det_pos.ne')] at h
  exact h

theorem factor (B : Matrix I J ℝ) (r : I → ℝ) (σ : ℝ) (u : J → ℝ) :
    joint B r σ u = marginal B r σ * posterior B r u := by
  unfold joint marginal posterior normalizer
  rw [← exp_add,det_nonsing_inv,Ring.inverse_eq_inv,log_inv]
  apply congrArg Real.exp
  have a := split B r u
  dsimp only at a ⊢
  linear_combination -a/2

theorem integrate (B : Matrix I J ℝ) (r : I → ℝ) (σ : ℝ) :
    (∫ u, joint B r σ u) = marginal B r σ := by
  simp_rw [factor]
  rw [integral_const_mul,probability,mul_one]

theorem bayes (B : Matrix I J ℝ) (r : I → ℝ) (σ : ℝ) (u : J → ℝ) :
    joint B r σ u / (∫ v, joint B r σ v) = posterior B r u := by
  rw [integrate,factor,mul_div_cancel_left₀ _ (by unfold marginal; positivity)]

end
end TopicsSampling.Patient
