import TopicsLean.Weights

namespace TopicsLean.Projection
open Finset

variable {I : Type*} [Fintype I]

/-- Chapter 12. A treatment residual D-P is orthogonal to every
    fitted control. The outcome error is orthogonal to both D and P.
    These three normal equations give the scalar residual score. -/
theorem partialScore (q D P Y C : I → ℝ) (b : ℝ)
    (balance : ∑ i, q i*(D i-P i)*C i = 0)
    (hD : ∑ i, q i*D i*(Y i-C i-b*D i) = 0)
    (hP : ∑ i, q i*P i*(Y i-C i-b*D i) = 0) :
    (∑ i, q i*(D i-P i)*Y i) = b*∑ i, q i*(D i-P i)*D i := by
  have h (i) : q i*D i*(Y i-C i-b*D i) - q i*P i*(Y i-C i-b*D i) =
      q i*(D i-P i)*Y i - b*(q i*(D i-P i)*D i) - q i*(D i-P i)*C i := by ring
  have hx := sum_congr (show (univ : Finset I) = univ from rfl) (fun i _ => h i)
  simp only [sum_sub_distrib, ← mul_sum, balance,hD,hP] at hx
  linarith

/-- Within a treatment arm let m and y be means, v the propensity
    variance, and b the slope from regressing Y on P in that arm. -/
theorem armMoment (q P Y : I → ℝ) (g m y v b : ℝ)
    (mass : ∑ i, q i = 1) (mean : ∑ i, q i*P i = m)
    (out : ∑ i, q i*Y i = y)
    (variance : ∑ i, q i*(P i-m)^2 = v)
    (score : ∑ i, q i*(P i-m)*(Y i-y-b*(P i-m)) = 0) :
    (∑ i, q i*(g-P i)*Y i) = (g-m)*y-b*v := by
  have h (i) :
      q i*(g-P i)*Y i = (g-m)*(q i*Y i) - y*(q i*P i) + (y*m)*q i -
        b*(q i*(P i-m)^2) - q i*(P i-m)*(Y i-y-b*(P i-m)) := by ring
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,out,mean,mass,variance,score]
  ring

/-- The same identity for the score against P. -/
theorem armVariance (q P : I → ℝ) (g m v : ℝ)
    (mass : ∑ i, q i = 1) (mean : ∑ i, q i*P i = m)
    (variance : ∑ i, q i*(P i-m)^2 = v) :
    (∑ i, q i*(g-P i)*P i) = (g-m)*m-v := by
  simpa using armMoment q P P g m m v 1 mass mean mean variance (by simp)

/-- Combine the two arms. The first two scores come from projecting D
    on the controls (including a constant), and the third from partialScore.
    The two fitted lines are evaluated at the treated and untreated means
    respectively. No causal interpretation is needed for the identity. -/
theorem mixture (ρ m₁ m₀ y₁ y₀ v₁ v₀ b₁ b₀ τ : ℝ)
    (intercept : ρ*(1-m₁) = (1-ρ)*m₀)
    (projection : ρ*((1-m₁)*m₁-v₁) + (1-ρ)*(-m₀*m₀-v₀) = 0)
    (outcome : ρ*((1-m₁)*y₁-b₁*v₁) + (1-ρ)*(-m₀*y₀-b₀*v₀) = τ*(ρ*(1-m₁)))
    (hn : ρ*v₁+(1-ρ)*v₀ ≠ 0) :
    let w := (1-ρ)*v₀/(ρ*v₁+(1-ρ)*v₀)
    let t := y₁ - (y₀+b₀*(m₁-m₀))
    let u := y₁+b₁*(m₀-m₁) - y₀
    τ = w*t+(1-w)*u := by
  intro w t u
  have proj : ρ*v₁+(1-ρ)*v₀ = ρ*(1-m₁)*(m₁-m₀) := by
    linear_combination -projection + m₀*intercept
  have out : ρ*(1-m₁)*(y₁-y₀-τ) = ρ*v₁*b₁+(1-ρ)*v₀*b₀ := by
    linear_combination outcome - y₀*intercept
  have wt : 1-w = ρ*v₁/(ρ*v₁+(1-ρ)*v₀) := by
    unfold w
    field_simp
  rw [wt]
  unfold w t u
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hn]
  linear_combination (τ-y₁+y₀)*proj - (m₁-m₀)*out

theorem convex (ρ v₁ v₀ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (h₁ : 0 ≤ v₁) (h₀ : 0 ≤ v₀) (hn : 0 < ρ*v₁+(1-ρ)*v₀) :
    (1-ρ)*v₀/(ρ*v₁+(1-ρ)*v₀) ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hi) h₀) hn.le,
    (div_le_one hn).mpr (le_add_of_nonneg_left (mul_nonneg lo h₁))⟩

/-- If the two conditional potential means lie on these same lines,
    averaging their difference on a target with mean score M gives
    exactly the corresponding projection contrast. -/
theorem identify (q P μ₁ μ₀ : I → ℝ) (M y₁ y₀ b₁ b₀ m₁ m₀ : ℝ)
    (mass : ∑ i, q i = 1) (mean : ∑ i, q i*P i = M)
    (h₁ : ∀ i, μ₁ i = y₁+b₁*(P i-m₁))
    (h₀ : ∀ i, μ₀ i = y₀+b₀*(P i-m₀)) :
    ∑ i, q i*(μ₁ i-μ₀ i) = y₁+b₁*(M-m₁)-(y₀+b₀*(M-m₀)) := by
  have h (i) : q i*(μ₁ i-μ₀ i) =
      (y₁-b₁*m₁-y₀+b₀*m₀)*q i + (b₁-b₀)*(q i*P i) := by
    rw [h₁,h₀]; ring
  simp only [h,sum_add_distrib,← mul_sum,mass,mean]
  ring

/-- Constant linear projection despite selection on X². Equal mass on
    -1,0,1, true propensity .8,.2,.8 and Y(0)=Y(1)=X². -/
theorem constantProjection :
    let x : Fin 3 → ℝ := ![-1,0,1]
    let p : Fin 3 → ℝ := ![4/5,1/5,4/5]
    let f : ℝ := 3/5
    (∑ i, (p i-f)) = 0 ∧ (∑ i, x i*(p i-f)) = 0 ∧
      (∑ i, p i*x i^2)/(∑ i, p i) -
      (∑ i, (1-p i)*x i^2)/(∑ i, (1-p i)) = 5/9 := by
  norm_num [Fin.sum_univ_succ]


/-- Split a residual moment using conditional arm distributions. -/
theorem splitMoment (q D P a c f : I → ℝ) (ρ : ℝ)
    (h₁ : ∀ i, ρ*a i = q i*D i) (h₀ : ∀ i, (1-ρ)*c i = q i*(1-D i)) :
    (∑ i, q i*(D i-P i)*f i) =
    ρ*(∑ i, a i*(1-P i)*f i)+(1-ρ)*(∑ i, c i*(0-P i)*f i) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← mul_assoc,← mul_assoc (1-ρ),← mul_assoc (1-ρ),h₁,h₀]
  ring

/-- Full finite-sample projection decomposition. q is the original
    distribution, a and c are its treated and control restrictions.
    C is the control part of the additive outcome fit. P is the linear
    treatment fit. Neither projection needs an inverse propensity. -/
theorem sampleMixture (q D P Y C a c : I → ℝ) (ρ τ m₁ m₀ y₁ y₀ v₁ v₀ b₁ b₀ : ℝ)
    (binary : ∀ i, D i = 0 ∨ D i = 1)
    (h₁ : ∀ i, ρ*a i = q i*D i) (h₀ : ∀ i, (1-ρ)*c i = q i*(1-D i))
    (na : ∑ i, a i = 1) (nc : ∑ i, c i = 1)
    (ma : ∑ i, a i*P i = m₁) (mc : ∑ i, c i*P i = m₀)
    (ya : ∑ i, a i*Y i = y₁) (yc : ∑ i, c i*Y i = y₀)
    (va : ∑ i, a i*(P i-m₁)^2 = v₁) (vc : ∑ i, c i*(P i-m₀)^2 = v₀)
    (sa : ∑ i, a i*(P i-m₁)*(Y i-y₁-b₁*(P i-m₁)) = 0)
    (sc : ∑ i, c i*(P i-m₀)*(Y i-y₀-b₀*(P i-m₀)) = 0)
    (hN : ∑ i, q i*(D i-P i) = 0)
    (hF : ∑ i, q i*(D i-P i)*P i = 0)
    (hC : ∑ i, q i*(D i-P i)*C i = 0)
    (hD : ∑ i, q i*D i*(Y i-C i-τ*D i) = 0)
    (hP : ∑ i, q i*P i*(Y i-C i-τ*D i) = 0)
    (rank : ρ*v₁+(1-ρ)*v₀ ≠ 0) :
    let w := (1-ρ)*v₀/(ρ*v₁+(1-ρ)*v₀)
    τ = w*(y₁-(y₀+b₀*(m₁-m₀)))+(1-w)*(y₁+b₁*(m₀-m₁)-y₀) := by
  have split (f) := splitMoment q D P a c f ρ h₁ h₀
  have hn := split (fun _ => 1)
  simp only [mul_one,hN] at hn
  simp only [mul_sub,mul_one,mul_zero,sum_sub_distrib,sum_const_zero,na,ma,mc] at hn
  have count : (∑ i, q i*(D i-P i)*D i) = ρ*(1-m₁) := by
    have eq (i) : q i*(D i-P i)*D i = ρ*(a i*(1-P i)) := by
      rw [← mul_assoc,h₁]
      rcases binary i with h|h <;> simp [h]
    simp_rw [eq]
    rw [← mul_sum]
    simp only [mul_sub,mul_one,sum_sub_distrib,na,ma]
  rw [split P,armVariance a P 1 m₁ v₁ na ma va,armVariance c P 0 m₀ v₀ nc mc vc,zero_sub] at hF
  have hy := partialScore q D P Y C τ hC hD hP
  rw [count,split Y,armMoment a P Y 1 m₁ y₁ v₁ b₁ na ma ya va sa,
    armMoment c P Y 0 m₀ y₀ v₀ b₀ nc mc yc vc sc,zero_sub] at hy
  exact mixture ρ m₁ m₀ y₁ y₀ v₁ v₀ b₁ b₀ τ (by linarith) hF hy rank

end TopicsLean.Projection
