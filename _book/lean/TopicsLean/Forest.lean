import TopicsLean.Panel

namespace TopicsLean.Forest
open MeasureTheory Finset TopicsLean.Panel

/-- Chapter 17. Random assignment factors the conditional regression risk.
    The baseline error and centered treatment contrast have no cross term. -/
theorem randomizedRisk (p u v a b : ℝ) :
    (1-p)*(v-a)^2+p*(u-a-b)^2 =
      (v-a+p*(u-v-b))^2+p*(1-p)*(u-v-b)^2 := by ring

/-- A common firm intercept cancels within a date and across dates.
    Heterogeneous effects multiply treatment before centering. -/
theorem withinFirm {T : Type*} [Fintype T] [Nonempty T] (α : ℝ)
    (b w τ : T → ℝ) (s : T) :
    let y := fun t => α + b t + w t*τ t
    y s - avg y = b s - avg b + w s*τ s - avg (fun t => w t*τ t) := by
  intro y
  have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg,y,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem demeanError {T : Type*} [Fintype T] (w τ : T → ℝ) (s : T) :
    w s*τ s-avg (fun t => w t*τ t) - (w s-avg w)*τ s =
      avg (fun t => w t*(τ s-τ t)) := by
  simp only [avg,mul_sub,sum_sub_distrib,← sum_mul]
  ring

/-- A symmetric law, including a centered Gaussian, annihilates odd
    functions. Use integrable scores for a statistical interpretation. -/
theorem oddIntegral (μ : Measure ℝ)
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (f : ℝ → ℝ) (odd : ∀ x, f (-x) = -f x) :
    (∫ x, f x ∂μ) = 0 := by
  have h := symm.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
  simp only [odd,integral_neg] at h
  linarith

/-- For any fixed intercept a, the slope equation alone identifies
    the slope if the second moment is positive. -/
theorem symmetricSlope (μ : Measure ℝ)
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (f : ℝ → ℝ) (a b k : ℝ)
    (shape : ∀ x, f x - f (-x) = 2*k*x)
    (finite : Integrable (fun x : ℝ => x^2) μ)
    (pos : 0 < ∫ x : ℝ, x^2 ∂μ)
    (score : Integrable (fun x => x*(f x-a-b*x)) μ)
    (normal : (∫ x, x*(f x-a-b*x) ∂μ) = 0) : b = k := by
  let g := fun x => x*(f x-a-b*x) + (b-k)*x^2
  have odd : ∀ x, g (-x) = -g x := by
    intro x
    dsimp [g]
    rw [show f (-x) = f x - 2*k*x by linarith [shape x]]
    ring
  have h := oddIntegral μ symm g odd
  unfold g at h
  rw [integral_add score (finite.const_mul _),normal,zero_add,integral_const_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right pos.ne')

theorem shapes (x : ℝ) :
    ((1+x)-(1+ -x) = 2*1*x) ∧
    (max x 0-max (-x) 0 = 2*(1/2)*x) ∧
    (Real.log (x^2)-Real.log ((-x)^2) = 2*0*x) := by
  constructor
  · ring
  constructor
  · rcases le_total x 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      ring
  · simp

/-- Exactly two of the 2^T row split patterns avoid sharing the firm. -/
theorem splitCount (n : ℕ) (hn : 0 < n) :
    let mono : Finset (Fin n → Bool) := {(fun _ => true),(fun _ => false)}
    (univ \ mono).card = 2^n-2 := by
  intro mono
  have neq : (fun _ : Fin n => true) ≠ (fun _ => false) := by
    intro e
    have := congrFun e ⟨0, hn⟩
    contradiction
  rw [card_sdiff (subset_univ _)]
  simp [mono,neq,Fintype.card_fun]

end TopicsLean.Forest
