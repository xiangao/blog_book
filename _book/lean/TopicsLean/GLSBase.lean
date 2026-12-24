import Mathlib
-- Adapted from Book 1. LinearEstimators 4–15, Efficiency 5–87, Panel 86–135, 164–181 and 212–231.
-- 6e8188dd5b4c1869c549615545f8b4c075ab60fc856e17ce31e18e0e584a9945  LinearEstimators.lean
-- 42075fb040714d2f486b5e25b1fbbda6e536edb3f79f9501e850288986b6107e  Efficiency.lean
-- 20097eb22a823518287e4ad16bd6b617367846268c14edfc0c4004649ecee066  Panel.lean
open Matrix
open scoped Matrix

namespace EconometricsGuide.LinearEstimators
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Chapters 1 and 3. In a whitened design, this is the GLS coefficient map. -/
noncomputable def leftInverse (X : Matrix n k ℝ) := (Xᵀ * X)⁻¹ * Xᵀ

theorem leftInverse_design (X : Matrix n k ℝ) (h : IsUnit (Xᵀ * X).det) :
    leftInverse X * X = 1 := by
  rw [leftInverse, Matrix.mul_assoc, nonsing_inv_mul _ h]
end EconometricsGuide.LinearEstimators
namespace EconometricsGuide.Efficiency
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- Chapters 3 and 5. S is the error or moment covariance; D is the design
or moment Jacobian. GLS and optimally weighted GMM have the same covariance algebra. -/
noncomputable def optimalMap (D : Matrix n k ℝ) (S : Matrix n n ℝ) :=
  (Dᵀ*S⁻¹*D)⁻¹ * (Dᵀ*S⁻¹)

theorem optimalLeftInverse (D : Matrix n k ℝ) (S : Matrix n n ℝ)
    (hg : IsUnit (Dᵀ*S⁻¹*D).det) :
    optimalMap D S * D = 1 := by
  rw [optimalMap, Matrix.mul_assoc, nonsing_inv_mul _ hg]

private theorem optimalMap_mul_covariance (D : Matrix n k ℝ) (S : Matrix n n ℝ)
    (hs : IsUnit S.det) : optimalMap D S * S = (Dᵀ*S⁻¹*D)⁻¹ * Dᵀ := by
  simp only [optimalMap, Matrix.mul_assoc, nonsing_inv_mul _ hs, Matrix.mul_one]

/-- Equation 17. Applying the efficient GMM coefficient map to moments
with covariance S gives the inverse weighted Jacobian Gram matrix. -/
theorem efficientGmmCovariance (D : Matrix n k ℝ) (S : Matrix n n ℝ)
    (hs : IsUnit S.det) (hg : IsUnit (Dᵀ*S⁻¹*D).det) :
    optimalMap D S * S * (optimalMap D S)ᵀ = (Dᵀ*S⁻¹*D)⁻¹ := by
  rw [optimalMap_mul_covariance D S hs, Matrix.mul_assoc, ← transpose_mul,
    optimalLeftInverse D S hg, transpose_one, Matrix.mul_one]

/-- Hausman covariance identity for an efficient linear estimator. With a
common design and error covariance S, the covariance of the difference
equals the difference of the covariance matrices. -/
theorem hausmanCovariance (D : Matrix n k ℝ) (S : Matrix n n ℝ) (C : Matrix k n ℝ)
    (hs : IsUnit S.det) (hg : IsUnit (Dᵀ*S⁻¹*D).det) (symm : Sᵀ = S)
    (leftInv : C*D = 1) :
    let A := optimalMap D S
    C*S*Cᵀ - A*S*Aᵀ = (C-A)*S*(C-A)ᵀ := by
  intro A
  let E := C-A
  have ed : E*D = 0 := by simp [E,A,Matrix.sub_mul,leftInv,optimalLeftInverse D S hg]
  have aS : A*S = (Dᵀ*S⁻¹*D)⁻¹ * Dᵀ := by
    exact optimalMap_mul_covariance D S hs
  have cross : A*S*Eᵀ = 0 := by
    rw [aS, Matrix.mul_assoc, ← transpose_mul,ed,transpose_zero,Matrix.mul_zero]
  have rev : E*S*Aᵀ = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero,symm,← Matrix.mul_assoc] using
      congrArg Matrix.transpose cross
  have c : E+A = C := sub_add_cancel _ _
  have gap : C*S*Cᵀ - A*S*Aᵀ = E*S*Eᵀ := by
    rw [← c,transpose_add,Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,cross,rev]
    abel
  exact gap

/-- The excess sandwich covariance of any other left inverse is positive
semidefinite whenever S is. This is an exact variance comparison for GLS
and a comparison of asymptotic covariance matrices for GMM. -/
theorem sandwichDominance (D : Matrix n k ℝ) (S : Matrix n n ℝ) (C : Matrix k n ℝ)
    (hs : IsUnit S.det) (hg : IsUnit (Dᵀ*S⁻¹*D).det) (symm : Sᵀ = S)
    (pos : ∀ a, 0 ≤ a ⬝ᵥ (S *ᵥ a)) (leftInv : C*D = 1) (v : k → ℝ) :
    let A := optimalMap D S
    0 ≤ v ⬝ᵥ ((C*S*Cᵀ - A*S*Aᵀ) *ᵥ v) := by
  intro A
  have gap := hausmanCovariance D S C hs hg symm leftInv
  change C*S*Cᵀ - A*S*Aᵀ = (C-A)*S*(C-A)ᵀ at gap
  rw [gap,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  exact pos _

/-- For positive definite error covariance, equality in the GLS variance
bound for one contrast holds precisely when its observation weights agree. -/
theorem glsContrastVarianceEquality (D : Matrix n k ℝ) (S : Matrix n n ℝ) (C : Matrix k n ℝ)
    (hs : IsUnit S.det) (hg : IsUnit (Dᵀ*S⁻¹*D).det) (symm : Sᵀ = S)
    (pos : ∀ a : n → ℝ, a ≠ 0 → 0 < a ⬝ᵥ (S *ᵥ a)) (leftInv : C*D = 1) (v : k → ℝ) :
    let A := optimalMap D S
    v ⬝ᵥ ((C*S*Cᵀ - A*S*Aᵀ) *ᵥ v) = 0 ↔ Cᵀ *ᵥ v = Aᵀ *ᵥ v := by
  intro A
  have gap := hausmanCovariance D S C hs hg symm leftInv
  change C*S*Cᵀ - A*S*Aᵀ = (C-A)*S*(C-A)ᵀ at gap
  rw [gap, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_sub, sub_mulVec, ← sub_eq_zero (a := Cᵀ *ᵥ v) (b := Aᵀ *ᵥ v)]
  constructor
  · intro h
    by_contra hn
    exact (pos _ hn).ne' h
  · intro h
    simp [h]

end EconometricsGuide.Efficiency
open Finset MeasureTheory
namespace EconometricsGuide.Panel
/-- Within a unit, the centered composite errors at two dates share the
unit-effect variance. The idiosyncratic variance adds only on the diagonal.
Orthogonality suffices for the cross terms to vanish. -/
theorem randomEffectsCovariance {Ω t : Type*} [MeasurableSpace Ω] [DecidableEq t]
    (P : Measure Ω) [IsProbabilityMeasure P] (a : Ω → ℝ) (e : t → Ω → ℝ)
    (A E : ℝ) (aa : Integrable (a*a) P)
    (ae : ∀ s, Integrable (a*e s) P) (ee : ∀ s u, Integrable (e s*e u) P)
    (unit : (∫ ω, (a*a) ω ∂P) = A) (orth : ∀ s, (∫ ω, (a*e s) ω ∂P) = 0)
    (dates : ∀ s u, (∫ ω, (e s*e u) ω ∂P) = if s=u then E else 0) (s u : t) :
    (∫ ω, (a ω+e s ω)*(a ω+e u ω) ∂P) = A + if s=u then E else 0 := by
  have decomp (ω) : (a ω+e s ω)*(a ω+e u ω) =
      ((a*a) ω+(a*e u) ω)+((a*e s) ω+(e s*e u) ω) := by simp; ring
  simp_rw [decomp]
  change (∫ ω, (a*a + a*e u) ω + (a*e s + e s*e u) ω ∂P) = _
  rw [integral_add (aa.add (ae u)) ((ae s).add (ee s u))]
  simp only [Pi.add_apply]
  rw [integral_add aa (ae u),
    integral_add (ae s) (ee s u), unit, orth, orth, dates]
  simp

open Matrix
open scoped Matrix

/-- Quasi-demeaning whitens the random-effects covariance up to the
idiosyncratic variance. P averages over the dates of one unit. -/
theorem randomEffectsGLS {t : Type*} [Fintype t] [Nonempty t] [DecidableEq t]
    (A E : ℝ) (ha : 0 ≤ A) (he : 0 < E) :
    let T : ℝ := Fintype.card t
    let P : Matrix t t ℝ := fun _ _ => T⁻¹
    let θ := 1-Real.sqrt (E/(E+T*A))
    let W := (1 : Matrix t t ℝ)-θ • P
    let V := E • (1 : Matrix t t ℝ)+(T*A) • P
    W*V*Wᵀ = E • (1 : Matrix t t ℝ) := by
  intro T P θ W V
  have ht : 0 < T := Nat.cast_pos.mpr Fintype.card_pos
  have denom : 0 < E+T*A := by positivity
  have idempotent : P*P = P := by
    ext i j
    simp [Matrix.mul_apply,P]
    change T*(T⁻¹*T⁻¹) = T⁻¹
    field_simp [ht.ne']
  have sym : Wᵀ = W := by
    simp [W,Matrix.transpose_sub,Matrix.transpose_smul,show Pᵀ = P from rfl]
  have root := Real.sq_sqrt (div_nonneg he.le denom.le)
  have norm := (eq_div_iff denom.ne').mp root
  rw [sym]
  dsimp only [W,V]
  simp only [sub_mul,mul_sub,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,idempotent,smul_smul,smul_add,smul_sub]
  match_scalars <;> dsimp [θ]
  nlinarith only [norm]
/-- FE regresses the demeaned outcome on the demeaned design. Its map is
a left inverse of the level design whenever the within Gram is invertible.
Under efficient RE GLS the difference of covariance matrices is exactly
the covariance of FE minus RE. M is the within transformation. -/
theorem withinGLSHausman {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (M S : Matrix n n ℝ) (D : Matrix n k ℝ)
    (hs : IsUnit S.det) (symm : Sᵀ = S) (hg : IsUnit (Dᵀ*S⁻¹*D).det)
    (hw : IsUnit ((M*D)ᵀ*(M*D)).det) :
    let F := LinearEstimators.leftInverse (M*D)*M
    let R := Efficiency.optimalMap D S
    F*S*Fᵀ-R*S*Rᵀ = (F-R)*S*(F-R)ᵀ := by
  intro F R
  apply Efficiency.hausmanCovariance D S F hs hg symm
  exact (Matrix.mul_assoc _ _ _).trans (LinearEstimators.leftInverse_design _ hw)

open Filter ProbabilityTheory
open scoped Topology

/-- Plugging the fitted components into quasi-demeaning is consistent even
at zero unit-effect variance. The population denominator must be positive. -/
theorem fittedQuasiDemeaning {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (fit : ℕ → Ω → ℝ × ℝ) (A E T : ℝ)
    (den : 0 < E+T*A) (hm : ∀ n, AEStronglyMeasurable (fit n) P)
    (consistent : TendstoInMeasure P fit atTop (fun _ => (A,E))) :
    let factor := fun z : ℝ × ℝ => 1-Real.sqrt (z.2/(z.2+T*z.1))
    TendstoInMeasure P (fun n ω => factor (fit n ω)) atTop (fun _ => factor (A,E)) := by
  intro factor
  have cc : ContinuousAt factor (A,E) := by
    dsimp [factor]
    fun_prop (disch := exact den.ne')
  have meas : Measurable factor := by dsimp [factor]; fun_prop
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (meas.comp_aemeasurable (hm n).aemeasurable).aestronglyMeasurable)).2
  intro ns hn
  obtain ⟨ms,hs,h⟩ := (consistent.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms,hs,h.mono fun ω hω => cc.tendsto.comp hω⟩

end EconometricsGuide.Panel
