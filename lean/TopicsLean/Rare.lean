import TopicsLean.Logit

namespace TopicsLean.Rare
open TopicsLean.Logit Real MeasureTheory Finset

/-- Chapter 24. On both sides of the logistic inflection point.
    A symmetric pair has a larger average than the risk at its center
    whenever the intercept is negative and the displacement nonzero. -/
theorem pairIdentity (a u : ℝ) :
    let e := exp (-a)
    let t := exp u
    prob (a+u)+prob (a-u)-2*prob a =
      e*(e-1)*(t-1)^2/((1+e)*(t+e)*(1+e*t)) := by
  intro e t
  have plus : prob (a+u) = t/(t+e) := by
    unfold prob t e
    rw [show -(a+u) = -a-u by ring,exp_sub]
    field_simp
  have minus : prob (a-u) = 1/(1+e*t) := by
    unfold prob e t
    rw [show -(a-u) = -a+u by ring,exp_add,one_div]
  rw [plus,minus]
  change t/(t+e) + 1/(1+e*t) - 2*(1+e)⁻¹ = _
  have he : 0 < e := exp_pos _
  have ht : 0 < t := exp_pos _
  field_simp
  ring

theorem paired (a u : ℝ) (ha : a < 0) (hu : u ≠ 0) :
    0 < prob (a+u)+prob (a-u)-2*prob a := by
  rw [pairIdentity]
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (neg_pos.mpr ha))
  have ht : exp u - 1 ≠ 0 := sub_ne_zero.mpr (by rw [← exp_zero]; exact exp_injective.ne hu)
  positivity

/-- U is the random shift of the intercept, e.g. 2X. -/
theorem marginal (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) (ha : a < 0)
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (spread : 0 < μ {x | x ≠ 0})
    (hi : Integrable (fun x => prob (a+x)) μ) :
    prob a < ∫ x, prob (a+x) ∂μ := by
  let f := fun x => prob (a+x)
  let g := fun x => f x+f (-x)-2*prob a
  have aux (x : ℝ) (hx : x ≠ 0) : 0 < g x := by
    simpa only [g,f,sub_eq_add_neg] using paired a x ha hx
  have hj : Integrable (fun x => f (-x)) μ := (symm.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding (g:=f)).mpr hi
  have hg : Integrable g μ := (hi.add hj).sub (integrable_const _)
  have h : 0 < ∫ x, g x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae _ hg).mpr
    · exact spread.trans_le (measure_mono fun x hx => (aux x hx).ne')
    · apply Filter.Eventually.of_forall
      intro x
      by_cases hx : x = 0
      · simp [hx,g,f,two_mul]
      · exact (aux x hx).le
  have eq := symm.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
  unfold g at h
  have add : Integrable (fun x => f x+f (-x)) μ := hi.add hj
  rw [integral_sub add (integrable_const _),integral_add (show Integrable f μ from hi) hj,eq] at h
  simp at h
  unfold f at h
  linarith

/-- Under independent rows, take the events to be the individual
    non-occurrences. Their probabilities use the marginal event risk. -/
theorem noEvents {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) (s : I → Set Ω) (q : ENNReal)
    (ind : ProbabilityTheory.iIndepSet s μ) (h : ∀ i, μ (s i) = 1-q) :
    μ (⋂ i, s i) = (1-q)^Fintype.card I := by
  simpa [h] using ind.meas_biInter univ

/-- On completely separated data there is an improving direction
    from every finite fit. s is the signed margin (2y-1)η. -/
theorem separation {I : Type*} [Fintype I] [Nonempty I] (s d : I → ℝ)
    (sep : ∀ i, 0 < d i) :
    (∑ i, log (prob (s i))) < ∑ i, log (prob (s i+d i)) := by
  refine sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_
  apply log_lt_log (by unfold prob; positivity)
  unfold prob
  rw [← one_div,← one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  exact add_lt_add_left (exp_lt_exp.mpr (neg_lt_neg (lt_add_of_pos_right _ (sep i)))) _

/-- With one covariate, the information matrix has entries A,B,C.
    Differentiate one half its log determinant in an arbitrary direction. -/
theorem logDetScore (A B C : ℝ → ℝ) (a b c : ℝ)
    (ha : HasDerivAt A a 0) (hb : HasDerivAt B b 0) (hc : HasDerivAt C c 0)
    (h : 0 < A 0*C 0-B 0^2) :
    HasDerivAt (fun t => log (A t*C t-B t^2)/2)
      ((C 0*a-2*B 0*b+A 0*c)/(2*(A 0*C 0-B 0^2))) 0 := by
  convert ((((ha.mul hc).sub (hb.pow 2)).log h.ne').div_const 2) using 1
  rw [div_mul_eq_div_div_swap]
  ring

/-- Substitute the directional derivatives of the three information
    entries. The adjustment is the hat diagonal times (1/2-p). -/
theorem leverageScore {I : Type*} [Fintype I] (w p x d : I → ℝ)
    (A B C : ℝ) :
    let v := fun i => w i*(1-2*p i)*d i
    let h := fun i => w i*(C-2*B*x i+A*x i^2)/(A*C-B^2)
    (C*(∑ i, v i)-2*B*(∑ i, v i*x i)+A*(∑ i, v i*x i^2))/(2*(A*C-B^2)) =
      ∑ i, d i*h i*(1/2-p i) := by
  intro v h
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold h v
  rw [div_mul_eq_div_div_swap]
  ring

end TopicsLean.Rare
