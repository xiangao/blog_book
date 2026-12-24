import TopicsLean.Chow

namespace TopicsLean.BlockFit
open Finset

variable {I J A B C D : Type*}

def stack (x : I → ℝ) (y : J → ℝ) : I ⊕ J → ℝ := Sum.elim x y

def block (X : A → I → ℝ) (Y : B → J → ℝ) (b : A × B) :=
  stack (X b.1) (Y b.2)

def joined (P : (I → ℝ) → I → ℝ) (Q : (J → ℝ) → J → ℝ) (v : I ⊕ J → ℝ) :=
  stack (P (v ∘ Sum.inl)) (Q (v ∘ Sum.inr))

variable [Fintype I] [Fintype J]

def loss (y x : I → ℝ) := ∑ i, (y i - x i)^2

def fits (X : A → I → ℝ) (y : I → ℝ) (a : A) :=
  ∀ c, loss y (X a) ≤ loss y (X c)

/-- Two samples may contain different observations and may index the
    same person. Stacking takes their tagged disjoint union. -/
theorem addLoss (y u : I → ℝ) (v w : J → ℝ) :
    loss (stack y v) (stack u w) = loss y u + loss v w := by
  simp [loss,stack,Fintype.sum_sum_type]

theorem ols (X : A → I → ℝ) (Y : B → J → ℝ) (y : I → ℝ) (v : J → ℝ) (a : A) (b : B) :
    fits (block X Y) (stack y v) (a,b) ↔ fits X y a ∧ fits Y v b := by
  simp only [fits,block,Prod.forall,addLoss]
  exact Chow.separate (fun u => loss y (X u)) (fun w => loss v (Y w)) a b

/-- An instrument projection returns the fitted column for any
    input, even if its first-stage coefficients are nonunique. -/
def projects (Z : C → I → ℝ) (P : (I → ℝ) → I → ℝ) :=
  ∀ x, ∃ c, P x = Z c ∧ fits Z x c

/-- First stage with separate excluded instruments and included controls. -/
theorem firstStage (Z : C → I → ℝ) (W : D → J → ℝ)
    (P : (I → ℝ) → I → ℝ) (Q : (J → ℝ) → J → ℝ)
    (hp : projects Z P) (hq : projects W Q) :
    projects (block Z W) (joined P Q) := by
  intro x
  obtain ⟨c,hc,fc⟩ := hp (x ∘ Sum.inl)
  obtain ⟨d,hd,fd⟩ := hq (x ∘ Sum.inr)
  refine ⟨(c,d),by simp only [joined,hc,hd,block],?_⟩
  have e : stack (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext i
    cases i <;> rfl
  simpa only [e] using (ols Z W _ _ c d).mpr ⟨fc,fd⟩

/-- If P is the linear instrument projection, P ∘ X is the fitted
    regressor design. No equality of instrument and regressor counts. -/
theorem twoStage (X : A → I → ℝ) (Y : B → J → ℝ)
    (Z : C → I → ℝ) (W : D → J → ℝ)
    (P : (I → ℝ) → I → ℝ) (Q : (J → ℝ) → J → ℝ)
    (hp : projects Z P) (hq : projects W Q)
    (y : I → ℝ) (v : J → ℝ) (a : A) (b : B) :
    projects (block Z W) (joined P Q) ∧
      (fits (joined P Q ∘ block X Y) (stack y v) (a,b) ↔
        fits (P ∘ X) y a ∧ fits (Q ∘ Y) v b) := by
  exact ⟨firstStage Z W P Q hp hq,ols (P ∘ X) (Q ∘ Y) y v a b⟩

omit [Fintype I] in
/-- A linear projection of a design's fitted vector agrees with
    projecting each column before multiplying by its coefficient. -/
theorem columns [Fintype A] (X : A → I → ℝ) (b : A → ℝ)
    (P : (I → ℝ) →ₗ[ℝ] (I → ℝ)) :
    P (∑ j, b j • X j) = ∑ j, b j • P (X j) := by simp

omit [Fintype I] [Fintype J] in
theorem linearJoined (P : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (Q : (J → ℝ) →ₗ[ℝ] (J → ℝ)) :
    ∃ R : (I ⊕ J → ℝ) →ₗ[ℝ] (I ⊕ J → ℝ), ∀ v, R v = joined P Q v := by
  let R : (I ⊕ J → ℝ) →ₗ[ℝ] (I ⊕ J → ℝ) :=
    { toFun := joined P Q
      map_add' := by
        intro x y
        funext k
        cases k with
        | inl i => exact congrFun (map_add P (x ∘ Sum.inl) (y ∘ Sum.inl)) i
        | inr i => exact congrFun (map_add Q (x ∘ Sum.inr) (y ∘ Sum.inr)) i
      map_smul' := by
        intro a x
        funext k
        cases k with
        | inl i => exact congrFun (map_smul P a (x ∘ Sum.inl)) i
        | inr i => exact congrFun (map_smul Q a (x ∘ Sum.inr)) i }
  exact ⟨R,fun _ => rfl⟩

/-- The residuals for the sandwich use the original columns. The
    second-stage normal equations nevertheless give the structural
    moments when the fitted regressors are instrument projections. -/
theorem structural (y x h z : I → ℝ)
    (orth : ∑ i, z i * (x i - h i) = 0) :
    ∑ i, z i * (y i - x i) = ∑ i, z i * (y i - h i) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  convert congrArg Neg.neg orth using 1
  · rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  · simp

theorem singleMoment (r s : ℝ) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ r*a+s*b = 0 := by
  by_cases h : s = 0
  · exact ⟨0,1,Or.inr one_ne_zero,by simp [h]⟩
  exact ⟨s,-r,Or.inl h,by ring⟩

/-- Four included membership possibilities, with neither contributing
    zero. Both expand and reshape yield exactly the retained losses. -/
theorem membership (s t : I → Bool) (a b : I → ℝ) :
    (∑ i, ((if s i then a i else 0) + (if t i then b i else 0))) =
      ∑ i ∈ univ.filter (fun i => s i), a i + ∑ i ∈ univ.filter (fun i => t i), b i := by
  simp only [sum_filter,sum_add_distrib]

/-- A common intercept can change the slope even when slopes are
    interacted. Points (0,0),(1,0) and (0,2),(1,2) give slopes 0,0
    separately but -1,1 with a common intercept. -/
theorem restrictedExample (c a b : ℝ) :
    c^2 + (c+a)^2 + (2-c)^2 + (2-c-b)^2 =
      2 + 2*(c-1)^2 + (c+a)^2 + (2-c-b)^2 ∧
    (c^2 + (c+a)^2 + (2-c)^2 + (2-c-b)^2 ≤ 2 ↔ c=1 ∧ a= -1 ∧ b=1) := by
  constructor
  · ring
  constructor
  · intro h
    have hc : c=1 := by nlinarith [sq_nonneg (c+a),sq_nonneg (2-c-b)]
    subst c
    constructor
    · rfl
    constructor <;> nlinarith [sq_nonneg (1+a),sq_nonneg (1-b)]
  · rintro ⟨rfl,rfl,rfl⟩; norm_num

end TopicsLean.BlockFit
