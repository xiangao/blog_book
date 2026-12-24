import Mathlib

-- Book 1, OLS.lean lines 7–57 and 80–106. PartialRegression.lean lines 160–207.
-- bf0660f39bedc6ed7a23ac49e27c4f3ceb5863146ff2055d771c25ffd7d4546b  OLS.lean
-- e31406705f90e84f4927e6a91ea1b33ead3b4b6c8117bb726a98451223ed2ab6  PartialRegression.lean
open Matrix
open scoped Matrix

namespace EconometricsGuide.OLS

variable {n k : Type*} [Fintype n] [Fintype k]

/-- Chapter 1, equation 2. Each row is one observation. -/
noncomputable def ssr (X : Matrix n k ℝ) (y : n → ℝ) (b : k → ℝ) : ℝ :=
  (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b)

private theorem dot_self_nonneg (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Exact change in SSR on moving any distance along a coefficient direction. -/
theorem ssr_step (X : Matrix n k ℝ) (y : n → ℝ) (b d : k → ℝ) (t : ℝ) :
    ssr X y (b + t • d) = ssr X y b -
      2 * t * ((Xᵀ *ᵥ (y - X *ᵥ b)) ⬝ᵥ d) + t ^ 2 * ((X *ᵥ d) ⬝ᵥ (X *ᵥ d)) := by
  rw [mulVec_transpose, ← dotProduct_mulVec]
  unfold ssr
  rw [mulVec_add, mulVec_smul, ← sub_sub]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (X *ᵥ d) y, dotProduct_comm (X *ᵥ d) (X *ᵥ b)]
  ring

/-- Equations 2–4, including singular designs. -/
theorem minimizesSSR_iff_normal (X : Matrix n k ℝ) (y : n → ℝ) (b : k → ℝ) :
    (∀ c, ssr X y b ≤ ssr X y c) ↔ Xᵀ *ᵥ (X *ᵥ b) = Xᵀ *ᵥ y := by
  classical
  rw [eq_comm (a := Xᵀ *ᵥ (X *ᵥ b)), ← sub_eq_zero, ← mulVec_sub]
  constructor
  · intro h
    ext j
    let d : k → ℝ := Pi.single j 1
    let a := (X *ᵥ d) ⬝ᵥ (X *ᵥ d)
    let z := (Xᵀ *ᵥ (y - X *ᵥ b)) ⬝ᵥ d
    have bound (t : ℝ) : 0 ≤ t^2 * a - 2*t*z := by
      have ht := h (b + t • d)
      rw [ssr_step] at ht
      dsimp [a, z]
      linarith
    have poly (t : ℝ) : 0 ≤ a*(t*t) + (-2*z)*t + 0 := by linarith only [bound t]
    have disc := discrim_le_zero poly
    simp only [discrim, mul_zero, sub_zero] at disc
    have hz : z = 0 := by nlinarith [sq_nonneg z]
    simpa [z, d, dotProduct_single] using hz
  · intro hr c
    have step := ssr_step X y b (c-b) 1
    simp [hr] at step
    linarith [dot_self_nonneg (X *ᵥ (c-b))]

/-- A least-squares coefficient exists even if the Gram matrix is singular. -/
theorem exists_minimizer (X : Matrix n k ℝ) (y : n → ℝ) :
    ∃ b, ∀ c, ssr X y b ≤ ssr X y c := by
  have ranges : LinearMap.range (Xᵀ * X).mulVecLin = LinearMap.range Xᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · change (Xᵀ * X).rank = Xᵀ.rank
      rw [rank_transpose_mul_self, rank_transpose]
  have mem : Xᵀ *ᵥ y ∈ LinearMap.range Xᵀ.mulVecLin := ⟨y, rfl⟩
  rw [← ranges] at mem
  obtain ⟨b, hb⟩ := mem
  exact ⟨b, (minimizesSSR_iff_normal X y b).2 (by rw [mulVec_mulVec]; exact hb)⟩

/-- All solutions give the same fitted vector. -/
theorem fitted_unique (X : Matrix n k ℝ) (y : n → ℝ) {b c : k → ℝ}
    (hb : ∀ a, ssr X y b ≤ ssr X y a) (hc : ∀ a, ssr X y c ≤ ssr X y a) :
    X *ᵥ b = X *ᵥ c := by
  have hg := ((minimizesSSR_iff_normal X y b).1 hb).trans
    ((minimizesSSR_iff_normal X y c).1 hc).symm
  have hk : b-c ∈ LinearMap.ker (Xᵀ * X).mulVecLin := by
    change (Xᵀ * X) *ᵥ (b-c) = 0
    rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_eq_zero.mpr hg
  rw [ker_mulVecLin_transpose_mul_self] at hk
  apply sub_eq_zero.mp
  simpa [LinearMap.mem_ker, mulVec_sub] using hk
end EconometricsGuide.OLS

namespace EconometricsGuide.PartialRegression
/-- With a treatment column and one intercept per stratum, all least-squares
minimizers have the same treatment slope exactly when some stratum contains
both arms. Unobserved strata do not affect the criterion. -/
theorem saturatedSlopeUnique {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S]
    (group : I → S) (treated : I → Bool) (y : I → ℝ) :
    let X : Matrix I (Option S) ℝ := fun i j => match j with
      | none => if treated i then 1 else 0
      | some s => if s = group i then 1 else 0
    (∀ b c, (∀ a, OLS.ssr X y b ≤ OLS.ssr X y a) →
      (∀ a, OLS.ssr X y c ≤ OLS.ssr X y a) → b none = c none) ↔
      ∃ i j, group i = group j ∧ treated i = true ∧ treated j = false := by
  classical
  intro X
  have pred (b : Option S → ℝ) i : (X *ᵥ b) i =
      (if treated i then b none else 0) + b (some (group i)) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_option,X,ite_mul]
  constructor
  · intro unique
    by_contra! noPair
    obtain ⟨b,hb⟩ := OLS.exists_minimizer X y
    let c : Option S → ℝ := fun j => match j with
      | none => b none + 1
      | some s => b (some s) - (if ∃ i, group i = s ∧ treated i = true then 1 else 0)
    have same : X *ᵥ c = X *ᵥ b := by
      funext i
      rw [pred,pred]
      cases h : treated i with
      | true =>
        have hit : ∃ j, group j = group i ∧ treated j = true := ⟨i,rfl,h⟩
        simp [c,hit]
      | false =>
        have miss : ¬ ∃ j, group j = group i ∧ treated j = true := by
          rintro ⟨j,g,t⟩
          simpa [h] using noPair j i g t
        simp [c,miss]
    have hc : ∀ a, OLS.ssr X y c ≤ OLS.ssr X y a := by simpa only [OLS.ssr,same] using hb
    have bad := unique b c hb hc
    change b none = b none + 1 at bad
    linarith
  · rintro ⟨i,j,g,hi,hj⟩ b c hb hc
    have eqn := OLS.fitted_unique X y hb hc
    have h₁ := congrFun eqn i
    have h₀ := congrFun eqn j
    simp only [pred,hi,hj,ite_true,ite_false,zero_add,g] at h₁ h₀
    simp at h₀
    linarith
end EconometricsGuide.PartialRegression
