import Mathlib

namespace TopicsLean.Targets
open Finset

variable {I : Type*} [Fintype I]

/-- Chapters 11 and 14. One population stratum contributes q*p to
    the treated mass and q*(1-p) to the control mass. A common tilt h
    selects the target distribution. -/
theorem tiltedMeans (q p h a b : I → ℝ)
    (overlap : ∀ i, 0 < p i ∧ p i < 1) :
    let u := fun i => q i*p i*(h i/p i)
    let v := fun i => q i*(1-p i)*(h i/(1-p i))
    (∑ i, u i*a i)/(∑ i, u i) - (∑ i, v i*b i)/(∑ i, v i) =
      (∑ i, q i*h i*(a i-b i))/(∑ i, q i*h i) := by
  intro u v
  have h₁ (i) : u i = q i*h i := by
    unfold u; field_simp [(overlap i).1.ne']
    ring
  have h₀ (i) : v i = q i*h i := by
    unfold v; field_simp [(sub_pos.mpr (overlap i).2).ne']
    ring
  simp only [h₁,h₀,mul_sub,sum_sub_distrib,sub_div]

theorem attGap (q p τ : I → ℝ) (ρ : ℝ) (hp : 0 < ρ) :
    (∑ i, q i*p i*τ i)/ρ - ∑ i, q i*τ i =
      (∑ i, q i*(p i-ρ)*τ i)/ρ := by
  have h (i) : q i*(p i-ρ)*τ i = q i*p i*τ i - ρ*(q i*τ i) := by ring
  simp only [h,sum_sub_distrib,← mul_sum,sub_div,mul_div_cancel_left₀ _ hp.ne']

/-- The conditional mean of the AIPW contrast in one stratum.
    Here p is the true treatment probability, e its working value,
    and a,b are working versions of the true conditional means u,v. -/
noncomputable def score (p e u v a b : ℝ) :=
  a-b + p*(u-a)/e - (1-p)*(v-b)/(1-e)

theorem remainder (p e u v a b : ℝ) (lo : 0 < e) (hi : e < 1) :
    score p e u v a b - (u-v) = (e-p)*((a-u)/e+(b-v)/(1-e)) := by
  unfold score
  field_simp [lo.ne',(sub_pos.mpr hi).ne']
  ring

theorem eitherModel (q p e u v a b : I → ℝ)
    (overlap : ∀ i, 0 < e i ∧ e i < 1)
    (correct : ∀ i, p i = e i ∨ (a i = u i ∧ b i = v i)) :
    ∑ i, q i*score (p i) (e i) (u i) (v i) (a i) (b i) =
      ∑ i, q i*(u i-v i) := by
  apply sum_congr rfl
  intro i _
  congr 1
  apply sub_eq_zero.mp
  rw [remainder _ _ _ _ _ _ (overlap i).1 (overlap i).2]
  rcases correct i with h | ⟨h,k⟩
  · simp [h]
  · simp [h,k]

/-- Weighted regression with intercepts in both arms has zero summed
    augmentations. The equality assumes the very same predictions. -/
theorem ipwra (D Y e a b : I → ℝ)
    (treated : ∑ i, D i*(Y i-a i)/e i = 0)
    (control : ∑ i, (1-D i)*(Y i-b i)/(1-e i) = 0) :
    ∑ i, score (D i) (e i) (Y i) (Y i) (a i) (b i) = ∑ i, (a i-b i) := by
  simp only [score,sum_sub_distrib,sum_add_distrib,treated,control,add_zero,sub_zero]

/-- Chapter 16. The augmented numerator for the treated target only
    needs the untreated regression. -/
theorem treatedRemainder (p e u v b : ℝ) (hi : e < 1) :
    p*(u-b) - (1-p)*e/(1-e)*(v-b) - p*(u-v) = (e-p)*(b-v)/(1-e) := by
  field_simp [(sub_pos.mpr hi).ne']
  ring

/-- Holding the fitted contrast fixed, changing the target can reverse
    the sign. Mass 1/2 in each stratum, effects 1 and -2. -/
theorem signChange :
    let τ : Fin 2 → ℝ := ![1,-2]
    let p : Fin 2 → ℝ := ![9/10,1/10]
    (∑ i, τ i)/2 = -1/2 ∧ (∑ i, p i*τ i)/(∑ i, p i) = 7/10 := by
  norm_num [Fin.sum_univ_succ]

/-- Capping the control odds generally breaks ATT balance even if
    the true probabilities were used. -/
theorem capChangesTarget :
    let p : Fin 2 → ℝ := ![1/4,3/4]
    let x : Fin 2 → ℝ := ![0,1]
    let w := fun i => (1-p i) * min 1 (p i/(1-p i))
    (∑ i, p i*x i)/(∑ i, p i) = 3/4 ∧
      (∑ i, w i*x i)/(∑ i, w i) = 1/2 := by
  norm_num [Fin.sum_univ_succ,min_def]

end TopicsLean.Targets
