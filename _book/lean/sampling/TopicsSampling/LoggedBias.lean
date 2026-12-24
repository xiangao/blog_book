module
public import TopicsSampling.LoggedMean

@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal
namespace TopicsSampling.Logged
noncomputable section

theorem opposite {f g : ℝ → ℝ} (i : Integrable f N) (j : Integrable g N)
    (k : Integrable (fun w => f w*g w) N)
    (anti : ∀ w z : ℝ, w^2 < z^2 → f z < f w)
    (mono : ∀ w z : ℝ, w^2 < z^2 → g w < g z) :
    (∫ w, f w*g w ∂N) < (∫ w, f w ∂N)*(∫ w, g w ∂N) := by
  have : NullSingletonClass N := nullSingletonClass_gaussianReal one_ne_zero
  have row (w : ℝ) : f w*g w + (∫ z, f z*g z ∂N) <
      f w*(∫ z, g z ∂N) + (∫ z, f z ∂N)*g w := by
    have a : ∀ᵐ z ∂N, z ≠ w := by simp [ae_iff]
    have b : ∀ᵐ z ∂N, z ≠ -w := by simp [ae_iff]
    have h : ∀ᵐ z ∂N, f w*g w + f z*g z < f w*g z + f z*g w := by
      filter_upwards [a,b] with z u v
      have h : z^2 ≠ w^2 := fun e => (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim u v
      rcases h.lt_or_gt with p|p
      · nlinarith only [mul_pos (sub_pos.mpr (anti _ _ p)) (sub_pos.mpr (mono _ _ p))]
      · nlinarith only [mul_pos (sub_pos.mpr (anti _ _ p)) (sub_pos.mpr (mono _ _ p))]
    have r := strict ((integrable_const (f w*g w)).add k)
      ((j.const_mul (f w)).add (i.mul_const (g w))) h
    simp only [Pi.add_apply,integral_add (integrable_const _) k,
      integral_add (j.const_mul _) (i.mul_const _),integral_const_mul,integral_mul_const] at r
    simpa using r
  have r := strict (k.add (integrable_const (∫ z, f z*g z ∂N)))
    ((i.mul_const (∫ z, g z ∂N)).add (j.const_mul (∫ z, f z ∂N))) (ae_of_all _ row)
  simp only [Pi.add_apply,integral_add k (integrable_const _),
    integral_add (i.mul_const _) (j.const_mul _),integral_const_mul,integral_mul_const,
    integral_const,probReal_univ,one_smul] at r
  linarith

def untreated (v : ℝ≥0) (ρ w : ℝ) := mean v (ρ*w)

theorem finiteBaseline (v : ℝ≥0) (ρ : ℝ) : Integrable (untreated v ρ) N := by
  let P := N.prod (gaussianReal 0 v)
  have i : MemLp (fun x : ℝ × ℝ => ρ*x.1+x.2) 2 P :=
    (((memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      measurePreserving_fst).const_mul _).add
      ((memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving measurePreserving_snd)
  suffices Integrable (fun x : ℝ × ℝ => baseline (ρ*x.1) x.2) P from this.integral_prod_left
  refine (i.integrable_sq.add (integrable_const |log 0.01|)).mono'
    (Measurable.aestronglyMeasurable (by unfold baseline; fun_prop)) (ae_of_all _ fun x => ?_)
  simp only [baseline, Real.norm_eq_abs, Pi.add_apply]
  have h := log_le_sub_one_of_pos (by positivity : 0 < (ρ*x.1+x.2)^2+0.01)
  have k := log_le_log (by norm_num : (0:ℝ) < 0.01)
    (show 0.01 ≤ (ρ*x.1+x.2)^2+0.01 by nlinarith)
  exact abs_le.mpr ⟨by linarith [neg_le_abs (log 0.01),sq_nonneg (ρ*x.1+x.2)],
    by linarith [abs_nonneg (log 0.01)]⟩

theorem finiteProp : Integrable propensity N := by
  suffices Integrable (fun x : ℝ × ℝ => assign x.1 x.2) (N.prod N) from this.integral_prod_left
  refine (integrable_const (1:ℝ)).mono'
    (Measurable.aestronglyMeasurable (by unfold assign; fun_prop)) (ae_of_all _ fun x => ?_)
  rw [norm_of_nonneg (interior _ _).1.le]
  exact (interior _ _).2.le

theorem negative {ρ : ℝ} {v : ℝ≥0} (h : ρ ≠ 0) (hv : v ≠ 0) :
    (∫ w, propensity w*untreated v ρ w ∂N) <
    (∫ w, propensity w ∂N)*(∫ w, untreated v ρ w ∂N) := by
  apply opposite finiteProp (finiteBaseline v ρ) _ (fun _ _ e => decreasing e)
  · intro w z e
    apply increasing hv
    rw [mul_pow,mul_pow]
    exact mul_lt_mul_of_pos_left e (sq_pos_of_ne_zero h)
  · exact (finiteBaseline v ρ).bdd_mul finiteProp.aestronglyMeasurable
      (c:=1) (ae_of_all _ fun w => by
        rw [norm_of_nonneg (overlap w).1.le]
        exact (overlap w).2.le)

def share := ∫ w, propensity w ∂N

theorem interiorShare : 0 < share ∧ share < 1 := by
  constructor
  · simpa [share] using strict (integrable_const 0) finiteProp
      (ae_of_all _ fun w => (overlap w).1)
  · simpa [share] using strict finiteProp (integrable_const (1:ℝ))
      (ae_of_all _ fun w => (overlap w).2)

theorem symmetry (f : ℝ → ℝ) (h : ∀ w, f (-w) = f w) (k : ℝ) :
    (∫ w, f w*(k*w) ∂N) = 0 := by
  have s : MeasurePreserving (fun x : ℝ => -x) N N :=
    ⟨by fun_prop, by simp [N,gaussianReal_map_neg]⟩
  have a := s.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun w => f w*(k*w))
  simp only [h,mul_neg,integral_neg] at a
  linarith

/-- Population normal equations after conditioning on W. The linear
    baseline controls have conditional mean kW in both treatment arms. -/
theorem slope {ρ : ℝ} {v : ℝ≥0} (h : ρ ≠ 0) (hv : v ≠ 0) (a b k : ℝ)
    (intercept : (∫ w, untreated v ρ w ∂N) + 2*share =
      a+b*share+(∫ w, 1*(k*w) ∂N))
    (treatment : (∫ w, propensity w*untreated v ρ w ∂N) + 2*share =
      (a+b)*share+(∫ w, propensity w*(k*w) ∂N)) :
    b = 2 + ((∫ w, propensity w*untreated v ρ w ∂N) -
      share*(∫ w, untreated v ρ w ∂N))/(share*(1-share)) ∧ b < 2 := by
  rw [symmetry (fun _ => 1) (by simp)] at intercept
  rw [symmetry propensity (by simp [propensity,assign])] at treatment
  have d := mul_pos interiorShare.1 (sub_pos.mpr interiorShare.2)
  have eq : b-2 = ((∫ w, propensity w*untreated v ρ w ∂N) -
      share*(∫ w, untreated v ρ w ∂N))/(share*(1-share)) := by
    rw [eq_div_iff d.ne']
    linear_combination share * intercept - treatment
  exact ⟨by linarith,sub_neg.mp (eq.trans_lt (div_neg_of_neg_of_pos
    (sub_neg.mpr (negative h hv)) d))⟩

/-- Any model containing the logged outcome term can attain zero excess
    prediction risk. With overlap a wrong treatment coefficient cannot. -/
theorem correct (e c : ℝ → ℝ) (b : ℝ) (p : ∀ᵐ x ∂N, 0 < e x ∧ e x < 1)
    (i : Integrable (fun x => (1-e x)*(c x-baseline 0 x)^2 +
      e x*(c x+b-(baseline 0 x+2))^2) N)
    (fit : (∫ x, (1-e x)*(c x-baseline 0 x)^2 +
      e x*(c x+b-(baseline 0 x+2))^2 ∂N) ≤ 0) : b = 2 := by
  by_contra bad
  suffices 0 < (∫ x, (1-e x)*(c x-baseline 0 x)^2 +
      e x*(c x+b-(baseline 0 x+2))^2 ∂N) from this.not_ge fit
  conv_lhs => rw [← integral_zero ℝ ℝ (μ := N)]
  apply strict (integrable_const _) i
  filter_upwards [p] with x hx
  have u := hx.1
  have v := sub_pos.mpr hx.2
  by_cases d : c x = baseline 0 x
  · have z : c x+b-(baseline 0 x+2) ≠ 0 := by intro e;apply bad;linarith
    positivity
  · have z := sub_ne_zero.mpr d
    positivity

end
end TopicsSampling.Logged
