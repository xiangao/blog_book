import TopicsLean.OutcomeWeights

namespace TopicsLean.WithinCells
open Matrix EconometricsGuide.OLS Finset
open scoped Matrix

variable {I S : Type*}

noncomputable def share (A : Finset I) (d : I → ℝ) :=
  (∑ i ∈ A, d i) / (A.card : ℝ)

noncomputable def avg (A : Finset I) (d y : I → ℝ) :=
  (∑ i ∈ A, d i*y i) / (∑ i ∈ A, d i)

noncomputable def contrast (A : Finset I) (d y : I → ℝ) :=
  avg A d y - avg A (fun i => 1-d i) y

noncomputable def mass (A : Finset I) (d : I → ℝ) :=
  (A.card:ℝ) * share A d * (1-share A d)

theorem shareCount (A : Finset I) (d : I → ℝ) :
    (A.card:ℝ)*share A d = ∑ i ∈ A, d i := by
  by_cases he : A = ∅
  · simp [he]
  rw [share,mul_div_cancel₀ _ (by exact_mod_cast card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he) : (A.card:ℝ) ≠ 0)]

theorem recover (A : Finset I) (d y : I → ℝ) (h : ∀ i, 0 ≤ d i) :
    (∑ i ∈ A, d i)*avg A d y = ∑ i ∈ A, d i*y i := by
  by_cases he : ∑ i ∈ A, d i = 0
  · have z := (sum_eq_zero_iff_of_nonneg (s := A) (f := d) (fun i _ => h i)).mp he
    rw [he,zero_mul]
    exact (sum_eq_zero fun i hi => by rw [z i hi,zero_mul]).symm
  rw [avg,mul_div_cancel₀ _ he]

theorem within (A : Finset I) (d y : I → ℝ) (binary : ∀ i, d i = 0 ∨ d i = 1) :
    (∑ i ∈ A, (d i-share A d)*y i) = mass A d * contrast A d y ∧
    (∑ i ∈ A, (d i-share A d)^2) = mass A d := by
  let p := share A d
  have t : (A.card:ℝ)*p = ∑ i ∈ A, d i := shareCount _ _
  have u : (A.card:ℝ)*(1-p) = ∑ i ∈ A, (1-d i) := by
    rw [mul_sub,mul_one,t,sum_sub_distrib]
    simp
  constructor
  · have h (i : I) : (d i-p)*y i = (1-p)*(d i*y i) - p*((1-d i)*y i) := by ring
    change (∑ i ∈ A, (d i-p)*y i) = A.card*p*(1-p)*(avg A d y - avg A (fun i => 1-d i) y)
    simp only [h,sum_sub_distrib,← mul_sum]
    rw [← recover A d y (fun i => by rcases binary i with e|e <;> simp [e]),
      ← recover A (fun i => 1-d i) y (fun i => by rcases binary i with e|e <;> simp [e]),← t,← u]
    ring
  · have h (i : I) : (d i-p)^2 = (1-2*p)*d i+p^2 := by
      rcases binary i with e|e <;> rw [e] <;> ring
    change (∑ i ∈ A, (d i-p)^2) = A.card*p*(1-p)
    simp only [h,sum_add_distrib,← mul_sum,← t,sum_const,nsmul_eq_mul]
    ring

variable [Fintype I] [Fintype S] [DecidableEq S]

def rows (g : I → S) (s : S) := univ.filter fun i => g i = s

def indicators (g : I → S) : Matrix I S ℝ := fun i s => if s = g i then 1 else 0

omit [Fintype I] in
theorem value (g : I → S) (a : S → ℝ) :
    indicators g *ᵥ a = a ∘ g := by
  funext i
  simp [indicators,mulVec,dotProduct,ite_mul]

/-- The realized shares solve the actual auxiliary regression. There
    is no requirement that the population propensity is linear. -/
theorem project (g : I → S) (d : I → ℝ) :
    let p := fun s => share (rows g s) d
    ∀ a, ssr (indicators g) d p ≤ ssr (indicators g) d a := by
  intro p
  rw [minimizesSSR_iff_normal,value]
  funext s
  change (∑ i, (if s = g i then (1:ℝ) else 0)*p (g i)) =
    ∑ i, (if s = g i then (1:ℝ) else 0)*d i
  have h (i : I) : (if s = g i then (1:ℝ) else 0)*p (g i) =
      if g i = s then p s else 0 := by
    by_cases e : g i = s
    · simp [e]
    · simp [e,Ne.symm e]
  simp only [h]
  simp only [ite_mul,one_mul,zero_mul,show ∀ i, (s = g i) = (g i = s) from fun i => propext eq_comm,
    ← sum_filter,sum_const,nsmul_eq_mul]
  exact shareCount (rows g s) d

theorem groupSum (g : I → S) (F : S → I → ℝ) :
    (∑ i, F (g i) i) = ∑ s, ∑ i ∈ rows g s, F s i := by
  rw [← sum_fiberwise univ g (fun i => F (g i) i)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ hi => by rw [(mem_filter.mp hi).2]

/-- Equation 9 from a least-squares minimizer on the original rows,
    allowing unobserved strata and strata containing just one arm. -/
theorem saturated (g : I → S) (d y : I → ℝ) (binary : ∀ i, d i = 0 ∨ d i = 1)
    (b : Option S → ℝ)
    (fit : ∀ a, ssr (OutcomeWeights.addD (indicators g) d) y b ≤
      ssr (OutcomeWeights.addD (indicators g) d) y a)
    (rank : 0 < ∑ s, mass (rows g s) d) :
    b none = (∑ s, mass (rows g s) d * contrast (rows g s) d y) / ∑ s, mass (rows g s) d := by
  let p := fun s => share (rows g s) d
  let r := d-indicators g *ᵥ p
  have hr : ∑ i, (r i)^2 = ∑ s, mass (rows g s) d := by
    simp only [r,value,Pi.sub_apply,Function.comp_apply]
    rw [groupSum g (fun s i => (d i-p s)^2)]
    exact sum_congr rfl fun s _ => (within (rows g s) d y binary).2
  have hy : ∑ i, r i*y i = ∑ s, mass (rows g s) d * contrast (rows g s) d y := by
    simp only [r,value,Pi.sub_apply,Function.comp_apply]
    rw [groupSum g (fun s i => (d i-p s)*y i)]
    exact sum_congr rfl fun s _ => (within (rows g s) d y binary).1
  have h := (OutcomeWeights.weights (indicators g) d y b p
    ⟨fun _ => 1,value _ _⟩ (project g d) fit (hr.trans_ne rank.ne')).1
  rw [← h,← hr,← hy]
  simp only [r,div_mul_eq_mul_div,← sum_div]

end TopicsLean.WithinCells
