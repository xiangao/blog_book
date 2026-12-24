import TopicsLean.ArmMixture

namespace TopicsLean.ScalarFit
open StratumLaw ArmLaw Finset

variable {S : Type*} [Fintype S] {V : Submodule ℝ (S → ℝ)}
    {q p f u v a c : S → ℝ} {τ ρ δ : ℝ}

/-- The treatment loss is the population squared error on a binary
    response. For empirical rows, p is the observed binary indicator. -/
theorem projection (nonneg : ∀ i, 0 ≤ q i) (mem : f ∈ V) :
    (∀ x ∈ V, rank q p f ≤ rank q p x) ↔ projects V q p f := by
  have step (x : S → ℝ) (t : ℝ) :
      rank q p (f+t • x) = rank q p f + (∑ i, q i * x i^2)*(t*t) +
        (-2*(∑ i, q i*(p i-f i)*x i))*t := by
    simp only [rank,StratumLaw.residual,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  constructor
  · intro fit
    refine ⟨mem,?_⟩
    intro x hx
    let A := ∑ i, q i * x i^2
    let z := ∑ i, q i*(p i-f i)*x i
    have quad (t : ℝ) : 0 ≤ A*(t*t) + (-2*z)*t + 0 := by
      have e := fit _ (V.add_mem mem (V.smul_mem t hx))
      rw [step] at e
      unfold A z
      linarith
    have d := discrim_le_zero quad
    simp only [discrim,mul_zero,sub_zero] at d
    change z = 0
    nlinarith [sq_nonneg z]
  · intro pr x hx
    have e := step (x-f) 1
    rw [one_smul,add_sub_cancel,pr.2 _ (V.sub_mem hx mem)] at e
    have h : 0 ≤ ∑ i, q i * ((x-f) i)^2 :=
      sum_nonneg fun i _ => mul_nonneg (nonneg i) (sq_nonneg _)
    linarith

/-- Restricting the outcome controls to any smaller linear space
    containing f leaves the additive treatment coefficient unchanged.
    In particular that space may be spanned by one and f. -/
theorem reduce {U : Submodule ℝ (S → ℝ)}
    (small : U ≤ V) (mem : f ∈ U) (aux : projects V q p f)
    (largeFit : fits V q p u v a τ) (smallFit : fits U q p u v c δ)
    (id : 0 < rank q p f) : τ = δ := by
  have hp : projects U q p f := ⟨mem, fun x hx => aux.2 x (small hx)⟩
  exact (formula aux largeFit id).trans (formula hp smallFit id).symm

/-- When f is constant, the residual-weighted coefficient collapses to
    the observed difference in arm means. Selection may still be present. -/
theorem flat (h : Law V q p f ρ) (flat : ∀ s, f s = ρ)
    (fit : fits V q p u v a τ) :
    τ = avg (treated q p ρ) v - avg (controls q p ρ) u := by
  have kr := (constantScore h flat).2
  have pos : 0 < rank q p f := by rw [kr]; exact mul_pos h.lo (sub_pos.mpr h.hi)
  have step (i : S) : q i*cross (p i) (f i) (u i) (v i) =
      ρ*(1-ρ)*(treated q p ρ i * v i - controls q p ρ i * u i) := by
    rw [(residualized ..).2,flat]
    linear_combination -(1-ρ)*v i*(arms h i).1 + ρ*u i*(arms h i).2
  rw [formula h.proj fit pos]
  change (∑ i, q i*cross (p i) (f i) (u i) (v i)) / rank q p f = _
  simp only [step,← mul_sum,sum_sub_distrib,kr,
    mul_div_cancel_left₀ _ (mul_pos h.lo (sub_pos.mpr h.hi)).ne']
  rfl

end TopicsLean.ScalarFit
