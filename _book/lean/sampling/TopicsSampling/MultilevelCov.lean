module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
open Real Matrix Finset
namespace TopicsSampling.Multilevel
noncomputable section

variable {I G S : Type*} [DecidableEq G] [DecidableEq S]

def share (x y : G) (v : ℝ) := if x = y then v else 0

/-- Agreement as a function of the two variance components. The
    state label alone suffices exactly when it determines the region. -/
theorem nested (r : I → G) (s : I → S) (v w : ℝ) (hw : w ≠ 0) :
    (∀ i j, share (r i) (r j) v + share (s i) (s j) w =
      share (r i) (r j) v + share (r i,s i) (r j,s j) w) ↔
      ∀ i j, s i = s j → r i = r j := by
  constructor
  · intro e i j hij
    by_contra h
    simpa [share,hij,h,hw] using e i j
  · intro f i j
    by_cases h : s i = s j
    · simp [share,h,f i j h]
    · simp [share,h]

/-- Under nesting the reversed model has only one identifiable
    intercept variance. It cannot separate the two components. -/
theorem reversed (r : I → G) (s : I → S) (h : ∀ i j, s i = s j → r i = r j)
    (a b : ℝ) (i j : I) :
    share (s i) (s j) a + share (s i,r i) (s j,r j) b = share (s i) (s j) (a+b) := by
  by_cases e : s i = s j
  · simp [share,e,h i j e]
  · simp [share,e]

theorem missing (r : I → G) (s : I → S) (v w a b : ℝ) (hv : 0 < v)
    {i j : I} (same : r i = r j) (diff : s i ≠ s j) :
    share (s i) (s j) a + share (s i,r i) (s j,r j) b ≠
      share (r i) (r j) v + share (r i,s i) (r j,s j) w := by
  simp [share,same,diff,hv.ne]

def design (r : I → G) (x : I → ℝ) : Matrix I G ℝ :=
  Matrix.of fun i g => share (r i) g (x i)

theorem gram [Fintype G] (r : I → G) (x : I → ℝ) (i j : I) :
    (design r x * (design r x)ᴴ) i j = share (r i) (r j) (x i*x j) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (r i)]
  · by_cases h : r i = r j <;> simp [design,share,h,eq_comm]
  · intro b _ hb
    simp [design,share,Ne.symm hb]
  · simp

/-- Cholesky loadings on two independent region effects produce
    intercept variance v, slope variance w and covariance k. -/
theorem loadings {v k w : ℝ} (hv : 0 < v) (psd : k^2 ≤ v*w) :
    ∃ a b c : ℝ, ∀ t u : ℝ, (a+b*t)*(a+b*u)+c*t*(c*u) = v+(t+u)*k+t*u*w := by
  refine ⟨√v,k/√v,√(w-k^2/v),fun t u => ?_⟩
  have q : 0 ≤ w-k^2/v := sub_nonneg.mpr ((div_le_iff₀ hv).mpr (by linarith))
  have e : (k/√v)^2 = k^2/v := by rw [div_pow,sq_sqrt hv.le]
  have f : √v*(k/√v) = k := by field_simp
  linear_combination (sq_sqrt hv.le) + (t+u)*f + t*u*e + t*u*(sq_sqrt q)

variable [Fintype G] [Fintype S] [DecidableEq I]

def cov (r : I → G) (s : I → S) (t : I → ℝ) (v k w z σ γ : ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j =>
    share (r i) (r j) (v+(t i+t j)*k+t i*t j*w) +
    share (r i,s i) (r j,s j) z + share i j ((σ*exp (γ*t i))^2)

/-- Includes the random-intercept-only model by setting k and w
    to zero. The state label can be local to a region. -/
theorem valid (r : I → G) (s : I → S) (t : I → ℝ)
    {v k w z σ γ : ℝ} (hv : 0 < v) (psd : k^2 ≤ v*w) (hz : 0 ≤ z) (hs : 0 < σ) :
    (cov r s t v k w z σ γ).PosDef := by
  obtain ⟨a,b,c,f⟩ := loadings hv psd
  let A := design r (fun i => a+b*t i)
  let B := design r (fun i => c*t i)
  let C := design (fun i => (r i,s i)) (fun _ => √z)
  let d := fun i => (σ*exp (γ*t i))^2
  have h : cov r s t v k w z σ γ = diagonal d + (A*Aᴴ+B*Bᴴ+C*Cᴴ) := by
    ext i j
    simp only [cov,of_apply,Matrix.add_apply,A,B,C,gram,mul_self_sqrt hz,diagonal_apply,d]
    by_cases e : r i = r j <;> simp only [share,ite_true,ite_false,e,f] <;> ring
  rw [h]
  exact (PosDef.diagonal (fun i => by unfold d; positivity)).add_posSemidef
    (((posSemidef_self_mul_conjTranspose A).add (posSemidef_self_mul_conjTranspose B)).add
      (posSemidef_self_mul_conjTranspose C))

/-- Read off v, k and w from cross-state within-region covariances
    at times (0,0), (0,1), (1,1). The same-state cross-time entry
    identifies the state component. The diagonal adds residual variance. -/
theorem recover (v k w z e : ℝ) :
    let C := fun t u : ℝ => v+(t+u)*k+t*u*w
    let D := C 0 1+z
    let V := C 0 0+z+e
    (C 0 0,C 0 1-C 0 0,C 1 1-2*C 0 1+C 0 0,D-C 0 1,V-C 0 0-(D-C 0 1)) =
      (v,k,w,z,e) := by
  simp only [Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

end
end TopicsSampling.Multilevel
