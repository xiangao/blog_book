import TopicsLean.BernoulliFit

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TopicsLean.Incidental
open Logit LogOdds BernoulliFit

/-- k dates at each of +1 and -1. The true intercept is zero.
    d is the observed difference between the two response fractions.
    w indicates that the unit has both successes and failures. -/
noncomputable def gap (a b : ℝ) := prob (a+b) - prob (a-b)

theorem envelope (a b : ℝ) (hb : 0 < b) : gap a b ≤ gap 0 b := by
  let x := exp (-a)
  let u := exp b
  have hx : 0 < x := exp_pos _
  have hu : 1 < u := one_lt_exp_iff.mpr hb
  have hp : 0 < u := exp_pos _
  have eq (r : ℝ) : gap r b =
      u/(u+exp (-r)) - 1/(1+exp (-r)*u) := by
    unfold gap prob
    rw [neg_add,neg_sub,sub_eq_add_neg b r,exp_add,exp_add,exp_neg b,mul_comm u (exp (-r))]
    change (1+exp (-r)*u⁻¹)⁻¹ - _ = _
    have hr := exp_pos (-r)
    field_simp
  rw [eq,eq 0,neg_zero,exp_zero,one_mul,← sub_nonneg]
  have iden : u/(u+1) - 1/(1+u) - (u/(u+x)-1/(1+x*u)) =
      (u-1)*u*(x-1)^2/((u+1)*(u+x)*(1+x*u)) := by
    field_simp
    ring
  change 0 ≤ u/(u+1) - 1/(1+u) - (u/(u+x)-1/(1+x*u))
  rw [iden]
  have := sub_pos.mpr hu
  positivity

theorem monotoneGap (a : ℝ) : Monotone (gap a) := by
  intro b c h
  exact sub_le_sub (increasing.monotone (by linarith : a+b ≤ a+c))
    (increasing.monotone (by linarith : a-c ≤ a-b))

/-- Negative log likelihood divided by k at the fitted intercepts,
    dropping terms constant in the slope. Concordant units have w=d=0. -/
noncomputable def term (a w d b : ℝ) :=
  w*(loss 0 (a+b) + loss 0 (a-b)) - d*b

theorem derivative (a w d b : ℝ) :
    HasDerivAt (term a w d) (w*gap a b-d) b := by
  have h := ((score 0 (a+b)).comp b ((hasDerivAt_id' b).const_add a)).add
    ((score 0 (a-b)).comp b ((hasDerivAt_id' b).const_sub a))
  simpa [Function.comp_def,term,gap,sub_eq_add_neg] using
    (h.const_mul w).sub ((hasDerivAt_id' b).const_mul d)

theorem bound (n : ℕ) (a w d : ℕ → ℝ) (b c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) (h : b ≤ c)
    (fit : IsLocalMin (fun t => ∑ i ∈ range n, term (a i) (w i) (d i) t) b) :
    (∑ i ∈ range n, d i) / (n:ℝ) ≤ ((∑ i ∈ range n, w i) / (n:ℝ)) * gap 0 c := by
  have hd : HasDerivAt (fun t => ∑ i ∈ range n, term (a i) (w i) (d i) t)
      (∑ i ∈ range n, (w i * gap (a i) b - d i)) b :=
    HasDerivAt.sum fun i _ => derivative _ _ _ _
  have he := fit.hasDerivAt_eq_zero hd
  rw [sum_sub_distrib,sub_eq_zero] at he
  rw [← he,div_mul_eq_mul_div,sum_mul]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((monotoneGap _ h).trans (envelope _ _ hc)) (hw i)) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Even arbitrarily long fixed panels can have a strictly positive
    limiting lower bound on the error of any finite dummy fit. -/
theorem separated (w d : ℕ → Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (wn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ w i ω)
    (wi : Integrable (w 0) P) (di : Integrable (d 0) P)
    (wind : ∀ i j, i ≠ j → IndepFun (w i) (w j) P)
    (dind : ∀ i j, i ≠ j → IndepFun (d i) (d j) P)
    (wid : ∀ i, IdentDistrib (w i) (w 0) P P)
    (did : ∀ i, IdentDistrib (d i) (d 0) P P)
    (mixed : (∫ ω, w 0 ω ∂P) < 1) (mean : (∫ ω, d 0 ω ∂P) = gap 0 b) :
    ∃ c > b, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ (a : ℕ → ℝ) (t : ℝ),
      IsLocalMin (fun s => ∑ i ∈ range n, term (a i) (w i ω) (d i ω) s) t → c < t := by
  let r := ∫ ω, w 0 ω ∂P
  have gp : 0 < gap 0 b := sub_pos.mpr (increasing (by linarith : 0-b < 0+b))
  have small : r * gap 0 b < gap 0 b := mul_lt_of_lt_one_left gp mixed
  have cont : Continuous prob := continuous_iff_continuousAt.mpr
    fun t => (probabilityDerivative _).continuousAt
  have cc : Continuous (fun t => r * gap 0 t) := by unfold gap; fun_prop
  have ev : ∀ᶠ t in 𝓝[>] b, r * gap 0 t < gap 0 b :=
    (cc.continuousWithinAt).eventually (gt_mem_nhds small)
  obtain ⟨c,hc,hlt⟩ := ((eventually_mem_nhdsWithin).and ev).exists
  have bc : b < c := hc
  refine ⟨c,bc,?_⟩
  filter_upwards [wn,strong_law_ae_real w wi wind wid,strong_law_ae_real d di dind did]
    with ω hw hW hD
  rw [mean] at hD
  filter_upwards [(hW.mul_const (gap 0 c)).eventually_lt hD hlt]
    with n hn
  intro a t fit
  exact lt_of_not_ge fun h => not_le.mpr hn (bound n a (fun i => w i ω) (fun i => d i ω)
    t c hw (hb.trans bc) h fit)

variable [IsProbabilityMeasure P]

theorem meanDifference {k : ℕ} (hk : 0 < k) (y : Bool × Fin k → Set Ω)
    (b : ℝ) (hm : ∀ i, MeasurableSet (y i))
    (law : ∀ i, P.real (y i) = prob (if i.1 then b else -b)) :
    (∫ ω, (∑ j, ((y (true,j)).indicator (1 : Ω → ℝ) ω -
                 (y (false,j)).indicator (1 : Ω → ℝ) ω)) / (k:ℝ) ∂P) = gap 0 b := by
  have hi (i) : Integrable ((y i).indicator (1 : Ω → ℝ)) P :=
    (integrable_const _).indicator (hm i)
  rw [integral_div,integral_finset_sum _ (f := fun j ω => (y (true,j)).indicator 1 ω -
    (y (false,j)).indicator 1 ω) (fun j _ => (hi (true,j)).sub (hi (false,j)))]
  simp_rw [integral_sub (hi _) (hi _),integral_indicator_one (hm _),law]
  have hn : (k:ℝ) ≠ 0 := by positivity
  simp [gap]
  rw [← mul_sub,mul_div_cancel_left₀ _ hn]

/-- Every fixed length leaves positive mass on all successes, which
    excludes a positive fraction of units from the dummy score. -/
theorem omission {T : Type*} [Fintype T] (y : T → Set Ω) (A : Set Ω)
    (ha : MeasurableSet A) (mixed : A ⊆ (⋂ i, y i)ᶜ)
    (hm : ∀ i, MeasurableSet (y i)) (law : ∀ i, 0 < P.real (y i))
    (ind : iIndepSet y P) : (∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P) < 1 := by
  have all : 0 < P.real (⋂ i, y i) := by
    have eq := ind.meas_biInter univ
    simp at eq
    unfold Measure.real
    rw [eq,ENNReal.toReal_prod]
    exact prod_pos fun i _ => law i
  rw [integral_indicator_one ha]
  refine lt_of_le_of_lt (measureReal_mono mixed) ?_
  rw [measureReal_compl (MeasurableSet.iInter hm)]
  simpa [Measure.real] using sub_lt_self (1:ℝ) all

end TopicsLean.Incidental
