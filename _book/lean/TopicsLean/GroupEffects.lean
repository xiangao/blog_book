import TopicsLean.OneStep
import TopicsLean.Contrasts

namespace TopicsLean.GroupEffects
open Finset Targets Contrasts

variable {I : Type*} [Fintype I]

/-- Chapter 40. Reconstruct the arm means from a treatment propensity,
    a marginal outcome regression and a varying conditional effect.
    The two residual corrections combine into the partialling-out
    residual divided by the conditional treatment variance. -/
theorem augmented (d y e m τ : ℝ) (lo : 0 < e) (hi : e < 1) (binary : d=0 ∨ d=1) :
    score d e y y (m+(1-e)*τ) (m-e*τ) =
    τ+(d-e)*(y-m-(d-e)*τ)/(e*(1-e)) := by
  unfold score
  rcases binary with rfl|rfl <;> field_simp [lo.ne',(sub_pos.mpr hi).ne'] <;> ring

/-- The mean of the augmented score recovers a prespecified group's
    effect. Apply the conditional cancellation before normalizing. -/
theorem target (q g p e u v a b : I → ℝ) (overlap : ∀ i, 0 < e i ∧ e i < 1)
    (correct : ∀ i, p i=e i ∨ (a i=u i ∧ b i=v i)) :
    (∑ i, q i*g i*score (p i) (e i) (u i) (v i) (a i) (b i))/(∑ i, q i*g i) =
    (∑ i, q i*g i*(u i-v i))/(∑ i, q i*g i) := by
  rw [eitherModel (fun i => q i*g i) p e u v a b overlap correct]

/-- The global partially linear slope and the ordinary ATE can differ.
    Two equally likely strata, effects zero and one, propensities 1/2
    and 1/10. The score in each stratum uses the true mean regression. -/
theorem unequal :
    let residual := fun p u θ : ℝ =>
      p*(u-p*u-θ*(1-p))*(1-p)+(1-p)*(0-p*u-θ*(0-p))*(0-p)
    residual (1/2) 0 (9/34) + residual (1/10) 1 (9/34) = 0 ∧
    score (1/2) (1/2) 0 0 0 0 / 2 + score (1/10) (1/10) 1 0 1 0 / 2 = 1/2 ∧
    (9:ℝ)/34 ≠ 1/2 := by norm_num [score]

noncomputable def mass (q g : I → ℝ) := ∑ i, q i*g i
noncomputable def effect (q g z : I → ℝ) := (∑ i, q i*g i*z i)/mass q g
noncomputable def influence (q g z : I → ℝ) (i : I) :=
  g i*(z i-effect q g z)/mass q g

theorem centered (q g z : I → ℝ) (h : 0 < mass q g) :
    ∑ i, q i*influence q g z i = 0 := by
  simp only [influence,← mul_div_assoc,← mul_assoc,mul_sub,sum_sub_distrib,← sum_mul,
    ← sum_div]
  change ((∑ i, q i*g i*z i)-mass q g*effect q g z)/mass q g = 0
  rw [effect,mul_div_cancel₀ _ h.ne',sub_self,zero_div]

/-- Differentiate weights on rows holding the score z fixed. The
    denominator derivative centers z at the group mean. This is a
    derivative of an oracle functional, not a rate theorem for a learner. -/
theorem perturb (q g z dq : I → ℝ) (h : 0 < mass q g) :
    HasDerivAt (fun t => effect (fun i => q i+t*dq i) g z)
      (∑ i, dq i*influence q g z i) 0 := by
  have d (i : I) : HasDerivAt (fun t => (q i+t*dq i)*g i) (dq i*g i) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (dq i)).const_add (q i)).mul_const (g i))
  have a := HasDerivAt.sum (u:=univ) (fun i _ => (d i).mul_const (z i))
  have b := HasDerivAt.sum (u:=univ) (fun i _ => d i)
  have h₀ : (∑ i, (q i+0*dq i)*g i) ≠ 0 := by simpa [mass] using h.ne'
  convert a.div b h₀ using 1
  simp only [influence,← mul_div_assoc,← mul_assoc,mul_sub,sum_sub_distrib,← sum_mul,
    ← sum_div,zero_mul,add_zero]
  unfold effect mass at *
  field_simp
  ring

theorem contrast (q g h z dq : I → ℝ) (hg : 0 < mass q g) (hh : 0 < mass q h) :
    HasDerivAt (fun t => effect (fun i => q i+t*dq i) g z -
      effect (fun i => q i+t*dq i) h z)
      (∑ i, dq i*(influence q g z i-influence q h z i)) 0 := by
  simp_rw [mul_sub,sum_sub_distrib]
  exact (perturb q g z dq hg).sub (perturb q h z dq hh)

theorem exclusive (q g h z : I → ℝ) (hg : ∀ i, g i*h i = 0) :
    let a := influence q g z
    let b := influence q h z
    cov q (a-b) (a-b) = cov q a a + cov q b b := by
  intro a b
  have hz : cov q b a = 0 := by
    apply sum_eq_zero
    intro i _
    rcases mul_eq_zero.mp (hg i) with e|e <;> simp [a,b,influence,e]
  rw [difference,hz,mul_zero,sub_zero,add_comm]

/-- With estimated group proportions the overall influence includes a
    between-group term. Treating proportions as fixed loses this term. -/
theorem mixture (p m n z : ℝ) :
    z-(p*m+(1-p)*n) = (z-m)+(1-p)*(m-n) ∧
    z-(p*m+(1-p)*n) = (z-n)-p*(m-n) := by constructor <;> ring

end TopicsLean.GroupEffects
