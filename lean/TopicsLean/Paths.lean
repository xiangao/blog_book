import TopicsLean.MethodsBase
import TopicsLean.Probit

namespace TopicsLean.Paths
open TopicsLean.Probit ProbabilityTheory Real

/-- Chapter 28. Index the four nested means by outcome treatment
    first, mediator treatment second. Cross the reference levels. -/
theorem crossed (m00 m01 m10 m11 : ℝ) :
    let acme0 := m01-m00
    let acme1 := m11-m10
    let ade0 := m10-m00
    let ade1 := m11-m01
    m11-m00=acme0+ade1 ∧ m11-m00=acme1+ade0 ∧
    acme1-acme0=ade1-ade0 ∧
    (m11-m00=acme0+ade0 ↔ acme1=acme0) := by
  dsimp only
  refine ⟨by ring,by ring,by ring,?_⟩
  constructor <;> intro h <;> linarith

/-- Linear structural equations with fixed unit disturbances.
    X may be continuous. A unit contrast gives the textbook products. -/
theorem linear (a b c u v x z : ℝ) :
    let M := fun t => c*t+u
    let Y := fun t r => a*t+b*r+v
    (∀ t, Y t (M z)-Y t (M x) = b*c*(z-x)) ∧
    (∀ t, Y z (M t)-Y x (M t) = a*(z-x)) ∧
    Y z (M z)-Y x (M x) = (a+b*c)*(z-x) := by
  dsimp only
  exact ⟨fun _ => by ring,fun _ => by ring,by ring⟩

/-- Under probit, even with no interaction on the latent scale,
    there exists a positive mediator shift with different risk changes
    at indices zero and one. -/
theorem probit :
    ∃ r : ℝ, 0 < r ∧ Φ (1+r)-Φ 1 < Φ r-Φ 0 := by
  have hp : gaussianPDFReal 0 1 1 < gaussianPDFReal 0 1 0 := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by norm_num)) (by positivity)
  let f := fun r => Φ r-Φ 0-(Φ (1+r)-Φ 1)
  have d : HasDerivAt f (gaussianPDFReal 0 1 0-gaussianPDFReal 0 1 1) 0 := by
    have h : HasDerivAt (fun r => Φ (1+r)) (gaussianPDFReal 0 1 1) 0 := by
      simpa using partialEffect 1 1
    exact ((cdfDerivative 0).sub_const _).sub (h.sub_const _)
  have hl := d.tendsto_slope_zero_right.eventually (lt_mem_nhds (sub_pos.mpr hp))
  obtain ⟨r,he,hr⟩ := (hl.and (Filter.eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  change 0 < r at hr
  change 0 < r⁻¹ • (f (0+r)-f 0) at he
  simp only [smul_eq_mul,f,zero_add,add_zero,sub_self,sub_zero] at he
  exact ⟨r,hr,sub_pos.mp (pos_of_mul_pos_right he (inv_nonneg.mpr hr.le))⟩

/-- Even if one divides point estimates, an arbitrarily small
    nonzero denominator amplifies a fixed numerator. -/
theorem ratio (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    ∃ t : ℝ, 0 < t ∧ t < 1/k ∧ k < a/t := by
  refine ⟨min (1/k) (a/k)/2,by positivity,?_,?_⟩
  · linarith [min_le_left (1/k) (a/k),one_div_pos.mpr hk]
  · rw [lt_div_iff₀ (by positivity),mul_comm]
    apply (lt_div_iff₀ hk).mp
    linarith [min_le_right (1/k) (a/k),div_pos ha hk]

end TopicsLean.Paths
