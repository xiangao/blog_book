import TopicsLean.Probit
import TopicsLean.LogOdds

namespace TopicsLean.SignedIPW
open Finset MeasureTheory ProbabilityTheory
open Set (Iic Ioi compl_Iic)
variable {I : Type*} [Fintype I]

/-- Exact arm decomposition. Coefficients on controls are subtracted.
    Either arm may have observations with negative within-arm weights. -/
theorem arms (d f y : I → ℝ) (c : ℝ) (binary : ∀ i, d i = 0 ∨ d i = 1) :
    (∑ i, (d i-f i)/c * y i) =
      (∑ i ∈ univ.filter (fun i => d i = 1), (1-f i)/c*y i) -
      (∑ i ∈ univ.filter (fun i => d i = 0), f i/c*y i) := by
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases binary i with h|h <;> simp [h,neg_div]

theorem totals (d f : I → ℝ) (c : ℝ) (binary : ∀ i, d i = 0 ∨ d i = 1)
    (ht : ∑ i, (d i-f i)/c*d i = 1)
    (hc : ∑ i, (d i-f i)/c*(1-d i) = -1) :
    (∑ i ∈ univ.filter (fun i => d i = 1), (1-f i)/c) = 1 ∧
    (∑ i ∈ univ.filter (fun i => d i = 0), f i/c) = 1 := by
  rw [sum_filter,sum_filter]
  constructor
  · refine Eq.trans ?_ ht
    exact sum_congr rfl fun i _ => by rcases binary i with h|h <;> simp [h,neg_div]
  · have h : (∑ i, if d i = 0 then f i/c else 0) =
        -(∑ i, (d i-f i)/c*(1-d i)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rcases binary i with h|h <;> simp [h,neg_div]
    linarith

theorem order (p q c : ℝ) (hp : 0 < p) (lt : p < q) (hq : q < 1) (hc : 0 < c) :
    (1-q)/c < (1-p)/c ∧ 1/q < 1/p ∧ p/c < q/c ∧ 1/(1-p) < 1/(1-q) :=
  ⟨div_lt_div_of_pos_right (by linarith) hc,one_div_lt_one_div_of_lt hp lt,
   div_lt_div_of_pos_right lt hc,one_div_lt_one_div_of_lt (by linarith) (by linarith)⟩

theorem signedControl (p q c : ℝ) (lt : p < q) (hc : 0 < c) :
    -q/c < -p/c := div_lt_div_of_pos_right (by linarith) hc

theorem ratio (p c : ℝ) (hp : 0 < p) (hq : p < 1) :
    ((1-p)/c)/(1/p) = p*(1-p)/c ∧ (p/c)/(1/(1-p)) = p*(1-p)/c ∧
    0 < 1/p ∧ 0 < 1/(1-p) := by
  refine ⟨?_,?_,by positivity,one_div_pos.mpr (sub_pos.mpr hq)⟩ <;>
    rw [div_div_eq_mul_div,div_one] <;> ring

theorem explosion (M : ℝ) (hm : 0 < M) (p : ℝ) (hp : 0 < p) (hl : p < 1/M) :
    M < 1/p := by
  exact (lt_div_iff₀ hp).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hm).mp hl)

/-- The probit link uses the actual standard Gaussian density. -/
theorem probit (z : ℝ) : 0 < Probit.Φ z ∧ Probit.Φ z < 1 := by
  have pos (s : Set ℝ) (hs : 0 < volume s) :
      0 < ∫ x in s, gaussianPDFReal 0 1 x := by
    have nz : Function.support (gaussianPDFReal 0 1) = Set.univ :=
      Set.eq_univ_of_forall fun x => (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (gaussianPDFReal_pos 0 1 x one_ne_zero).le)
      (integrable_gaussianPDFReal 0 1).integrableOn).mpr
    rwa [nz,Set.univ_inter]
  refine ⟨pos (Iic z) (by simp),?_⟩
  have h := integral_add_compl (μ := volume) (measurableSet_Iic (a := z))
    (integrable_gaussianPDFReal 0 1)
  rw [compl_Iic,integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h
  unfold Probit.Φ
  linarith [pos (Ioi z) (by simp)]

end TopicsLean.SignedIPW
