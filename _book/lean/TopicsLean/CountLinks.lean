import TopicsLean.Counts
import TopicsLean.LogOdds

namespace TopicsLean.Counts
open MeasureTheory ProbabilityTheory Real Filter Interactions Logit
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem gate (z : ℝ) :
    prob z = exp z/(1+exp z) ∧ 1-prob z = prob (-z) ∧
    ∀ b : ℝ, b = 0 ∨ b = 1 → b ≠ prob z := by
  have h := LogOdds.interior z
  refine ⟨?_,?_,fun b hb => ?_⟩
  · unfold prob
    rw [exp_neg]
    have := exp_pos z
    field_simp
    ring
  · unfold prob
    rw [neg_neg,exp_neg]
    have := exp_pos z
    field_simp
    ring
  · rcases hb with rfl|rfl
    · exact h.1.ne
    · exact h.2.ne'

theorem kept (b y : ℝ) (hb : b = 0 ∨ b = 1) :
    (b*y = 0 ↔ b = 0 ∨ y = 0) ∧ (b = 1 → b*y = y) ∧
    log (1+b*y) = b*log (1+y) := by
  rcases hb with rfl|rfl <;> simp

theorem floorZero (v : ℝ) : ⌊exp v⌋ = 0 ↔ v < 0 := by
  rw [Int.floor_eq_zero_iff]
  simp [le_of_lt (exp_pos v),exp_lt_one_iff]

/-- A fitted constant inflation probability and the positive mass
    function obtained after conditioning away all zero outcomes. -/
theorem mixture (B : Ω → ℝ) (h : Integrable B P) (m q : ℝ) (hm : 0 < m)
    (hp : 0 < ∫ i, B i ∂P) (hu : (∫ i, B i ∂P) < 1) :
    let p := ∫ i, B i ∂P
    prob (log ((1-p)/p)) = 1-p ∧
    (∫ i, 1-B i+B i*exp (-m) ∂P) = 1-p+p*exp (-m) ∧
    (∫ i, B i*q ∂P)/(p*(1-exp (-m))) = q/(1-exp (-m)) := by
  intro p
  change 0 < p at hp
  change p < 1 at hu
  refine ⟨?_,?_,?_⟩
  · rw [(gate _).1, exp_log (div_pos (sub_pos.mpr hu) hp)]
    field_simp
  · have hg : Integrable (fun i => 1-B i) P := (integrable_const _).sub h
    rw [integral_add hg (h.mul_const (exp (-m))),
      integral_sub (integrable_const _) h,integral_mul_const]
    simp [p]
  · rw [integral_mul_const]
    change p*q/_ = _
    have hh : 0 < 1-exp (-m) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    field_simp
    ring

theorem logGap (Y : Ω → ℝ) (nn : ∀ w, 0 ≤ Y w)
    (hi : Integrable Y P) (hl : Integrable (fun w => log (1+Y w)) P)
    (vary : ¬ Y =ᵐ[P] fun _ => ∫ w, Y w ∂P) :
    (∫ w, log (1+Y w) ∂P) < log (1+∫ w, Y w ∂P) := by
  let m := ∫ w, Y w ∂P
  have pm : 0 < 1+m := by have : 0 ≤ m := integral_nonneg nn; linarith
  let g := fun w => log (1+m)+(Y w-m)/(1+m)
  have hg : Integrable g P :=
    (integrable_const _).add ((hi.sub (integrable_const m)).div_const _)
  have eq : ∫ w, g w ∂P = log (1+m) := by
    unfold g
    have t : Integrable (fun i => (Y i-m)/(1+m)) P :=
      (hi.sub (integrable_const m)).div_const _
    rw [integral_add (integrable_const _) t,
      integral_div,integral_sub hi (integrable_const _)]
    simp [m]
  have bound (w) : log (1+Y w) ≤ g w ∧ (Y w ≠ m → log (1+Y w) < g w) := by
    have p : 0 < 1+Y w := by linarith [nn w]
    have e : (1+Y w)/(1+m)-1 = (Y w-m)/(1+m) := by field_simp
    have l := log_le_sub_one_of_pos (div_pos p pm)
    rw [e,log_div p.ne' pm.ne'] at l
    unfold g
    refine ⟨by linarith,fun hn => ?_⟩
    have t := log_lt_sub_one_of_pos (div_pos p pm) (by
      rw [Ne,div_eq_iff pm.ne']; intro h; apply hn; linarith)
    rw [e,log_div p.ne' pm.ne'] at t
    linarith
  have le : (fun w => log (1+Y w)) ≤ᵐ[P] g := Eventually.of_forall fun w => (bound w).1
  rw [← show (∫ w, g w ∂P) = log (1+∫ w, Y w ∂P) from eq]
  refine lt_of_le_of_ne (integral_mono_ae hl hg le) fun e => vary ?_
  filter_upwards [(integral_eq_iff_of_ae_le hl hg le).mp e] with w hw
  exact by_contra fun ne => ((bound w).2 ne).ne hw

/-- On four equally likely rows take X=(0,0,1,1), Z=(0,0,-1,1).
    Both Z and XZ average to zero. The nonlinear retention law has
    different averages across X even though the covariance vanishes. -/
theorem uncorrelated (a b : ℝ) :
    let p := prob (log 2)
    let q := (prob (log 2 - log 2)+prob (log 2 + log 2))/2
    p = 2/3 ∧ q = 13/20 ∧ log (q*exp (a+b))-log (p*exp a) < b := by
  intro p q
  have e : p = 2/3 := by unfold p; rw [(gate _).1,exp_log (by norm_num)]; norm_num
  have f : q = 13/20 := by
    unfold q
    rw [sub_self,(gate 0).1,(gate (_+_)).1,exp_add,exp_log (by norm_num)]
    norm_num
  refine ⟨e,f,?_⟩
  rw [e,f,dependentGate _ _ _ _ (by norm_num) (by norm_num)]
  apply add_lt_of_neg_right
  apply log_neg <;> norm_num

/-- For fixed positive NB size, write the mean parameter as the
    success fraction q = mean / (mean + size). The two terms that
    depend on this fraction have weights m and k. -/
theorem nbTarget (m k q : ℝ) (hm : 0 < m) (hk : 0 < k)
    (l : 0 < q) (u : q < 1) (different : q ≠ m/(m+k)) :
    let t := m/(m+k)
    m*log q + k*log (1-q) < m*log t + k*log (1-t) := by
  intro t
  have a : 0 < t := by unfold t; positivity
  have e : 1-t = k/(m+k) := by unfold t; field_simp
  have b : 0 < 1-t := by rw [e]; positivity
  have d : q/t ≠ 1 := by rwa [Ne,div_eq_iff a.ne',one_mul]
  have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos l a) d) hm
  have j := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (sub_pos.mpr u) b)) hk.le
  rw [log_div l.ne' a.ne'] at h
  rw [log_div (sub_pos.mpr u).ne' b.ne'] at j
  have z : m*(q/t-1)+k*((1-q)/(1-t)-1) = 0 := by
    rw [e]
    unfold t
    field_simp
    ring
  linarith

/-- The conditional variance in the example has the NB2 form.
    This identifies a variance function only. -/
theorem dispersion (m p : ℝ) (hm : 0 < m) (hp : 0 < p) (hu : p < 1) :
    p*m+p*(1-p)*m^2 = p*m+(p*m)^2/(p/(1-p)) ∧ p*m < p*m+p*(1-p)*m^2 := by
  have h := sub_pos.mpr hu
  constructor
  · field_simp
    ring
  · exact lt_add_of_pos_right _ (by positivity)

end TopicsLean.Counts
