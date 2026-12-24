module
public import TopicsSampling.PolicyValue
public import TopicsSampling.WageTest

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace TopicsSampling.Campaign
noncomputable section

/-- Binary potential outcomes. CATE fixes only the difference of the
    two switcher shares. -/
theorem types (p00 p01 p10 p11 : ℝ) (total : p00+p01+p10+p11 = 1)
    (a : 0 ≤ p00) (b : 0 ≤ p01) (c : 0 ≤ p10) (d : 0 ≤ p11) :
    (p01+p11)-(p10+p11) = p01-p10 ∧
    max 0 ((p01+p11)-(p10+p11)) ≤ p01 ∧
    p01 ≤ min (p01+p11) (1-(p10+p11)) := by
  rw [max_le_iff,le_min_iff]
  constructor
  · ring
  exact ⟨⟨b,by linarith⟩,by constructor <;> linarith⟩

theorem sameMargins (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1/2) :
    0 ≤ 1/2-t ∧ (1/2-t)+t+t+(1/2-t) = 1 ∧
      t+(1/2-t)=1/2 ∧ 0 ≤ t := by
  exact ⟨by linarith,by ring,by ring,l⟩

variable {I : Type*} [Fintype I]

/-- Feasible treatment probabilities lie between zero and one.
    The cutoff condition permits randomization within ties. -/
theorem capacity (y d r : I → ℝ) (c : ℝ)
    (same : ∑ i, d i = ∑ i, r i)
    (lo : ∀ i, y i < c → d i ≤ r i)
    (hi : ∀ i, c < y i → r i ≤ d i) :
    ∑ i, r i*y i ≤ ∑ i, d i*y i := by
  have e : 0 ≤ ∑ i, (d i-r i)*(y i-c) := by
    apply sum_nonneg
    intro i _
    rcases lt_trichotomy (y i) c with h|h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (lo i h)) (sub_nonpos.mpr h.le)
    · simp [h]
    · exact mul_nonneg (sub_nonneg.mpr (hi i h)) (sub_nonneg.mpr h.le)
  simp only [mul_sub,sub_mul,sum_sub_distrib,← sum_mul,same] at e
  linarith

theorem regret (y t d r : I → ℝ) (fit : ∑ i, r i*t i ≤ ∑ i, d i*t i) :
    (∑ i, r i*y i) - (∑ i, d i*y i) ≤ ∑ i, |r i-d i| * |y i-t i| := by
  have e : (∑ i, (r i-d i)*(y i-t i)) ≤ ∑ i, |r i-d i| * |y i-t i| :=
    sum_le_sum fun i _ => by rw [← abs_mul]; exact le_abs_self _
  simp only [sub_mul,mul_sub,sum_sub_distrib] at e
  linarith

/-- The two calibration slopes multiply the forest mean and its
    centered prediction. A unit differential slope and a positive
    differential slope correspond to different hypotheses. -/
theorem calibration (y x r : I → ℝ) (m a b : ℝ)
    (h : ∀ i, y i = a*m+b*x i+r i)
    (cx : ∑ i, x i = 0) (cr : ∑ i, r i = 0)
    (orth : ∑ i, x i*r i = 0) :
    (∑ i, y i) = Fintype.card I*(a*m) ∧
    (∑ i, x i*y i) = b*∑ i, x i^2 := by
  constructor
  · simp [h,sum_add_distrib,← mul_sum,cx,cr]
  have e (i) : x i*y i = x i*(a*m)+b*x i^2+x i*r i := by rw [h];ring
  simp only [e,sum_add_distrib,← sum_mul,← mul_sum,cx,orth,zero_mul,zero_add,add_zero]

/-- In a fresh randomized sample at propensity one half the paired
    incremental IPW score has conditional variance d²(y1+y0)². -/
theorem fresh (y1 y0 d : ℝ) :
    (2*d*y1-2*d*y0)/2 = d*(y1-y0) ∧
    ((2*d*y1-d*(y1-y0))^2+(-2*d*y0-d*(y1-y0))^2)/2 =
      (d*(y1+y0))^2 := by
  constructor <;> ring

/-- Exchangeable fixed allocations have these marginal and pair
    probabilities by counting positions and ordered pairs. -/
theorem fixedCounts (n k l π same diff : ℝ) (hn : 1 < n) (hk : 0 < k) (hl : 0 < l)
    (one : n*π = k) (two : n*(n-1)*same = k*(k-1)) (ab : n*(n-1)*diff = k*l) :
    π/k = 1/n ∧ π/(k*k) = 1/(n*k) ∧
      same/(k*k) = (k-1)/(n*(n-1)*k) ∧ diff/(k*l) = 1/(n*(n-1)) := by
  have h : 0 < n := by linarith
  have g : 0 < n-1 := by linarith
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp
  · linear_combination one
  · linear_combination one
  · linear_combination two
  · linear_combination ab

end
end TopicsSampling.Campaign
