module
public import TopicsSampling.FoldVariance
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section
open Matrix MeasureTheory Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace TopicsSampling.Spatial
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

theorem error (X Z : Matrix I K ℝ) (b t : K → ℝ) (u : I → ℝ)
    (a : ℝ) (h : IsUnit (a • (Zᵀ*X)).det)
    (normal : Zᵀ *ᵥ (X *ᵥ t+u-X *ᵥ b) = 0) :
    b-t = (a • (Zᵀ*X))⁻¹ *ᵥ (a • (Zᵀ *ᵥ u)) := by
  rw [mulVec_sub,mulVec_add,sub_eq_zero] at normal
  have d : (Zᵀ*X) *ᵥ (b-t) = Zᵀ *ᵥ u := by
    rw [← mulVec_mulVec,mulVec_sub,mulVec_sub,← normal,add_sub_cancel_left]
  rw [← d,← smul_mulVec,mulVec_mulVec,nonsing_inv_mul _ h,one_mulVec]

/-- G is the normalized cross moment between the instrumented and
    actual regressors. S is the corresponding regressor-error moment.
    No row independence is assumed. -/
theorem limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : ℕ → Ω → Matrix K K ℝ) (S b : ℕ → Ω → K → ℝ)
    (M : Matrix K K ℝ) (q t : K → ℝ) (h : M.det ≠ 0)
    (x : TendstoInMeasure P G atTop (fun _ => M))
    (z : TendstoInMeasure P S atTop (fun _ => q))
    (m : ∀ n, AEStronglyMeasurable (b n) P)
    (eq : ∀ᶠ n in atTop, ∀ w, b n w - t = (G n w)⁻¹ *ᵥ (S n w)) :
    TendstoInMeasure P b atTop (fun _ => t + M⁻¹ *ᵥ q) := by
  have a : ContinuousAt Inv.inv M := continuousAt_matrix_inv M (by
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by funext y; rw [Ring.inverse_eq_inv]]
    exact continuousAt_inv₀ h)
  have c : Continuous (fun p : Matrix K K ℝ × (K → ℝ) => t + p.1 *ᵥ p.2) := by
    unfold mulVec dotProduct; fun_prop
  apply (exists_seq_tendstoInMeasure_atTop_iff m).mpr
  intro s hs
  obtain ⟨j,hj,e⟩ := (x.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨k,hk,f⟩ := (z.comp (hs.comp hj).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨j ∘ k,hj.comp hk,?_⟩
  filter_upwards [e,f] with w he hf
  have v := a.tendsto.comp (he.comp hk.tendsto_atTop)
  refine (c.continuousAt.tendsto.comp (v.prodMk_nhds hf)).congr' ?_
  filter_upwards [(hs.comp (hj.comp hk)).tendsto_atTop.eventually eq] with n hn
  simp only [Function.comp_apply] at hn
  exact (show t + (G (s (j (k n))) w)⁻¹ *ᵥ S (s (j (k n))) w =
      b (s (j (k n))) w by rw [← hn w,add_sub_cancel])

theorem inconsistent (M : Matrix K K ℝ) (q t : K → ℝ) (h : IsUnit M.det) (e : q ≠ 0) :
    t + M⁻¹ *ᵥ q ≠ t := by
  intro z
  have a := add_left_cancel (z.trans (add_zero t).symm)
  apply e
  rw [← one_mulVec q,← mul_nonsing_inv _ h,← mulVec_mulVec,a,mulVec_zero]

/-- Perfectly correlated centered errors. A common shock ±1 with
    equal probabilities leaves the intercept unbiased but never
    consistent. The residuals and conventional standard error vanish. -/
theorem commonShock [Nonempty I] (t : ℝ) (d : Bool) :
    let e := if d then (1:ℝ) else -1
    let b := (∑ _ : I, (t+e))/(Fintype.card I:ℝ)
    |b-t| = 1 ∧ (∑ _ : I, (t+e-b)^2) = 0 ∧ ((t+1)+(t-1))/2 = t := by
  intro e b
  have z : b = t+e := by
    unfold b
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  rw [z]
  cases d <;> simp [e]

end
end TopicsSampling.Spatial
