import TopicsLean.ExtremumBase
import TopicsLean.PoissonLaw

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TopicsLean.AllocationLimit
open EconometricsGuide.Extremum PoissonLaw

variable {Θ Ω : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Ω]
  {P : Measure Ω} [MeasurableSpace C(Θ,ℝ)] [BorelSpace C(Θ,ℝ)]

noncomputable def average (L : ℕ → Ω → C(Θ,ℝ)) (n : ℕ) (ω : Ω) : C(Θ,ℝ) :=
  (n:ℝ)⁻¹ • ∑ i ∈ range n, L i ω

/-- The Banach-space strong law gives uniform convergence directly.
    One draw is the entire continuous criterion for one unit. -/
theorem consistent (L : ℕ → Ω → C(Θ,ℝ)) (b : Θ) (est : ℕ → Ω → Θ)
    (int : Integrable (L 0) P)
    (ind : ∀ i j, i ≠ j → IndepFun (L i) (L j) P)
    (ident : ∀ i, IdentDistrib (L i) (L 0) P P)
    (unique : ∀ c, c ≠ b → (∫ ω, L 0 ω b ∂P) < ∫ ω, L 0 ω c ∂P)
    (fit : ∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ n in atTop,
      average L n ω (est n ω) ≤ average L n ω b + δ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => est n ω) atTop (𝓝 b) := by
  let Q := ∫ ω, L 0 ω ∂P
  have sep : ∀ c, c ≠ b → Q b < Q c := by
    intro c ne
    simpa only [Q,ContinuousMap.integral_apply int] using unique c ne
  filter_upwards [strong_law_ae L int ind ident,fit] with ω h hf
  apply argminLimit Q (fun n => average L n ω) b _ (compactCriterionGap Q b Q.continuous sep) _ hf
  intro δ hd
  filter_upwards [Metric.tendsto_nhds.mp h δ hd] with n hn
  intro t
  rw [dist_eq_norm] at hn
  exact (ContinuousMap.norm_coe_le_norm (average L n ω - Q) t).trans_lt hn

variable {T : Type*} [Fintype T] [Nonempty T]

noncomputable def gap (p q : T → ℝ) :=
  ∑ i, p i * (log (p i)-log (q i))

omit [Nonempty T] in
theorem gibbs (p q : T → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    0 ≤ gap p q ∧ (gap p q = 0 ↔ p = q) := by
  let f := fun i => p i * (log (p i)-log (q i)) - (p i-q i)
  have eq : gap p q = ∑ i, f i := by simp [gap,f,sum_sub_distrib,sp,sq]
  have bound (i) : 0 ≤ f i := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hq i) (hp i))) (hp i).le
    rw [log_div (hq i).ne' (hp i).ne',mul_sub (p i) (_ / _) 1,mul_div_cancel₀ _ (hp i).ne'] at h
    unfold f
    linarith
  refine ⟨(sum_nonneg (fun i _ => bound i)).trans_eq eq.symm,?_,?_⟩
  · intro h
    rw [eq] at h
    funext i
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => bound j)).mp h i (mem_univ i)
    by_contra ne
    have u := add_one_lt_exp (sub_ne_zero.mpr
      (show log (q i) ≠ log (p i) from fun he => ne (log_injOn_pos (hp i) (hq i) he.symm)))
    rw [exp_sub,exp_log (hq i),exp_log (hp i)] at u
    have v := (lt_div_iff₀ (hp i)).mp u
    unfold f at e
    linarith
  · rintro rfl
    simp [gap]

theorem logRatio (x z : T → ℝ) (y : T → ℕ) :
    log (cell x y)-log (cell z y) =
      ∑ j, (y j:ℝ)*(log (prob x j)-log (prob z j)) := by
  rw [logCell,logCell,add_sub_add_left_eq_sub,score,score]
  simp only [prob,log_div (exp_pos _).ne' (pos _).ne',log_exp,mul_sub,sum_sub_distrib,← sum_mul]

theorem shares (x z : T → ℝ) :
    prob x = prob z ↔ ∃ a : ℝ, ∀ j, z j = x j + a := by
  constructor
  · intro h
    refine ⟨log (W z)-log (W x),fun j => ?_⟩
    have l := congrArg log (congrFun h j)
    simp only [prob,log_div (exp_pos _).ne' (pos _).ne',log_exp] at l
    linarith
  · rintro ⟨a,h⟩
    have hz : W z = W x * exp a := by simp only [W,h,exp_add,sum_mul]
    funext j
    rw [prob,prob,h,hz,exp_add,mul_div_mul_right _ _ (exp_pos a).ne']

/-- If total expected count is positive, any alternative differing by
    more than a unit-wide shift incurs positive population loss. -/
theorem strict (x z : Ω → T → ℝ) (n : Ω → ℝ) (nn : ∀ ω, 0 ≤ n ω)
    (id : 0 < P {ω | 0 < n ω ∧ ¬ ∃ a, ∀ j, z ω j = x ω j + a})
    (im : Integrable (fun ω => n ω * gap (prob (x ω)) (prob (z ω))) P) :
    0 < ∫ ω, n ω * gap (prob (x ω)) (prob (z ω)) ∂P := by
  have p (u : T → ℝ) (j : T) : 0 < prob u j := div_pos (exp_pos _) (pos u)
  have g (ω) := gibbs _ _ (p (x ω)) (p (z ω)) (normalized _) (normalized _)
  apply (integral_pos_iff_support_of_nonneg (fun ω => mul_nonneg (nn ω) (g ω).1) im).mpr
  apply id.trans_le
  apply measure_mono
  rintro ω ⟨hn,hz⟩
  exact mul_ne_zero hn.ne' fun h => hz ((shares _ _).mp ((g ω).2.mp h))

/-- Fixed panel length. L is the per-unit conditional negative
    log likelihood. The moment condition tests the conditional count
    means against each candidate log allocation ratio. -/
theorem poisson (L : ℕ → Ω → C(Θ,ℝ)) (b : Θ) (est : ℕ → Ω → Θ)
    (int : Integrable (L 0) P)
    (ind : ∀ i j, i ≠ j → IndepFun (L i) (L j) P)
    (ident : ∀ i, IdentDistrib (L i) (L 0) P P)
    (x : Ω → Θ → T → ℝ) (y : Ω → T → ℕ) (n : Ω → ℝ) (nn : ∀ ω, 0 ≤ n ω)
    (model : ∀ ω c, L 0 ω c = -log (cell (x ω c) (y ω)))
    (id : ∀ c, c ≠ b → 0 < P {ω | 0 < n ω ∧ ¬ ∃ a, ∀ j, x ω c j = x ω b j + a})
    (moment : ∀ c j, let r := fun ω => log (prob (x ω b) j) - log (prob (x ω c) j)
      Integrable (fun ω => (y ω j:ℝ)*r ω) P ∧
      Integrable (fun ω => n ω*(prob (x ω b) j*r ω)) P ∧
      (∫ ω, (y ω j:ℝ)*r ω ∂P) = ∫ ω, n ω*(prob (x ω b) j*r ω) ∂P)
    (fit : ∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ k in atTop,
      average L k ω (est k ω) ≤ average L k ω b + δ) :
    ∀ᵐ ω ∂P, Tendsto (fun k => est k ω) atTop (𝓝 b) := by
  apply consistent L b est int ind ident _ fit
  intro c ne
  have ev (t : Θ) : Integrable (fun ω => L 0 ω t) P :=
    (ContinuousMap.evalCLM ℝ t).integrable_comp int
  rw [← sub_pos,← integral_sub (ev c) (ev b)]
  simp only [model,neg_sub_neg,logRatio]
  rw [integral_finset_sum _ (fun j _ => (moment c j).1)]
  have im : Integrable (fun ω => n ω * gap (prob (x ω b)) (prob (x ω c))) P := by
    simp only [gap,mul_sum]
    exact integrable_finset_sum _ fun j _ => (moment c j).2.1
  have h := strict _ _ _ nn (id c ne) im
  simp only [gap,mul_sum] at h
  rw [integral_finset_sum _ (fun j _ => (moment c j).2.1)] at h
  simpa only [fun j => (moment c j).2.2] using h

end TopicsLean.AllocationLimit
