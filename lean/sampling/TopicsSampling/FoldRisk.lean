module
public import TopicsSampling.HistoryLaw
public import TopicsSampling.Small

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TopicsSampling.Fold
noncomputable section

variable {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem tail {X : ℕ → Ω → ℝ} :
    TendstoInMeasure P X atTop 0 ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.real {w | ε ≤ |X n w|}) atTop (𝓝 0) := by
  simp only [tendstoInMeasure_iff_measureReal_norm,Pi.zero_apply,sub_zero,Real.norm_eq_abs]

/-- A training-measurable upper bound on a conditional moment need
    only tend to zero in probability. Truncate on the training event
    before applying Markov's inequality. -/
theorem localize (H : ℕ → MeasurableSpace Ω) (R X : ℕ → Ω → ℝ)
    (h : ∀ n, H n ≤ M) (m : ∀ n, Measurable[H n] (R n))
    (r : TendstoInMeasure P R atTop 0)
    (F : ℝ → ℝ) (pos : ∀ x : ℝ, 0 ≤ F x)
    (detect : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x, ε ≤ |x| → c ≤ F x)
    (bound : ∀ n (s : Set Ω), MeasurableSet[H n] s → ∀ δ : ℝ, 0 < δ →
      (∀ w ∈ s, R n w ≤ δ) →
      IntegrableOn (fun w => F (X n w)) s P ∧ (∫ w in s, F (X n w) ∂P) ≤ δ) :
    TendstoInMeasure P X atTop 0 := by
  apply tail.mpr
  intro ε he
  obtain ⟨c,hc,d⟩ := detect ε he
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let δ := c*(η/2)
  have hp : 0 < δ := by unfold δ; positivity
  filter_upwards [(tail.mp r δ hp).eventually_lt_const (half_pos hη)] with n hn
  let s := {w | |R n w| < δ}
  have ms : MeasurableSet[H n] s := (m n) (isOpen_lt
    (continuous_id.abs : Continuous (fun x : ℝ => |x|)) (continuous_const (y:=δ))).measurableSet
  have a := bound n s ms δ hp (fun w hw => (le_abs_self _).trans (le_of_lt hw))
  have b := mul_meas_ge_le_integral_of_nonneg
    (μ:=P.restrict s) (f:=fun w => F (X n w)) (ae_of_all _ fun w => pos _) a.1 c
  rw [measureReal_restrict_apply' (h n _ ms)] at b
  have u : {w | ε ≤ |X n w|} ⊆ {w | δ ≤ |R n w|} ∪ ({w | c ≤ F (X n w)} ∩ s) := by
    intro w hw
    rcases le_or_gt δ |R n w| with k|k
    · exact Or.inl k
    · exact Or.inr ⟨d _ hw,k⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine (measureReal_mono u).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  have v := le_of_mul_le_mul_left (b.trans a.2) hc
  linarith

/-- Fold residuals are conditionally centered. Orthogonality is needed
    within a fold only. State it on each training event, allowing the
    training sets of different folds to overlap. -/
theorem second (J : Finset ℕ) (D : ℕ → Ω → ℝ) (Q : Measure Ω)
    (i : ∀ a ∈ J, ∀ b ∈ J, Integrable (fun w => D a w * D b w) Q)
    (o : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (∫ w, D a w * D b w ∂Q) = 0) :
    Integrable (fun w => (∑ a ∈ J, D a w)^2) Q ∧
    (∫ w, (∑ a ∈ J, D a w)^2 ∂Q) = ∑ a ∈ J, ∫ w, D a w * D a w ∂Q := by
  have k := fun a ha => integrable_finsetSum J (i a ha)
  simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
  refine ⟨integrable_finsetSum J k,?_⟩
  rw [integral_finsetSum J k]
  apply sum_congr rfl
  intro a ha
  rw [integral_finsetSum J (i a ha)]
  exact sum_eq_single_of_mem a ha fun b hb e => o a ha b hb (Ne.symm e)

def noise (J : ℕ → Finset ℕ) (D : ℕ → ℕ → Ω → ℝ) (n : ℕ) (w : Ω) :=
  (Real.sqrt n)⁻¹ * ∑ i ∈ J n, D n i w

def squares (J : ℕ → Finset ℕ) (D : ℕ → ℕ → Ω → ℝ) (n : ℕ) (w : Ω) :=
  (∑ i ∈ J n, (D n i w)^2) / n

/-- D is fitted score minus oracle score minus its conditional drift.
    R bounds the conditional second moment of each held-out row. We
    impose no joint integrability requirement across different folds. -/
structure Valid (P : Measure Ω) (J : ℕ → Finset ℕ) (D : ℕ → ℕ → Ω → ℝ) where
  H : ℕ → MeasurableSpace Ω
  R : ℕ → Ω → ℝ
  sub : ∀ n, H n ≤ M
  size : ∀ n, (J n).card ≤ n
  meas : ∀ n, Measurable[H n] (R n)
  small : TendstoInMeasure P R atTop 0
  risk : ∀ n, Integrable (R n) P
  moment : ∀ n, ∀ i ∈ J n, ∀ j ∈ J n, Integrable (fun w => D n i w * D n j w) P
  diagonal : ∀ n (s : Set Ω), MeasurableSet[H n] s → ∀ i ∈ J n,
    (∫ w in s, D n i w * D n i w ∂P) ≤ ∫ w in s, R n w ∂P
  off : ∀ n (s : Set Ω), MeasurableSet[H n] s → ∀ i ∈ J n, ∀ j ∈ J n, i ≠ j →
    (∫ w in s, D n i w * D n j w ∂P) = 0

variable {J : ℕ → Finset ℕ} {D : ℕ → ℕ → Ω → ℝ}

theorem diagonalSum (v : Valid P J D) (n : ℕ) (s : Set Ω) (ms : MeasurableSet[v.H n] s)
    (δ : ℝ) (pos : 0 < δ) (good : ∀ w ∈ s, v.R n w ≤ δ) :
    (∑ i ∈ J n, ∫ w in s, D n i w * D n i w ∂P) / n ≤ δ := by
  rcases n.eq_zero_or_pos with hn|hn
  · simpa [hn] using pos.le
  have b : (∫ w in s, v.R n w ∂P) ≤ δ := by
    have a := setIntegral_mono_on (v.risk n).integrableOn (integrable_const δ).integrableOn
      (v.sub n _ ms) good
    rw [setIntegral_const,smul_eq_mul] at a
    exact a.trans (mul_le_of_le_one_left pos.le measureReal_le_one)
  rw [div_le_iff₀ (by positivity),mul_comm]
  refine (sum_le_sum (fun i hi => (v.diagonal n s ms i hi).trans b)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v.size n) pos.le

theorem centeredSum (v : Valid P J D) : TendstoInMeasure P (noise J D) atTop 0 := by
  apply localize v.H v.R _ v.sub v.meas v.small (fun x => x^2) (fun _ => sq_nonneg _)
  · intro ε he
    refine ⟨ε^2,by positivity,fun x hx => ?_⟩
    simpa using pow_le_pow_left₀ he.le hx 2
  intro n s ms δ hd good
  obtain ⟨i,k⟩ := second (J n) (D n) (P.restrict s)
    (fun a ha b hb => (v.moment n a ha b hb).integrableOn) (v.off n s ms)
  simp only [noise,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  refine ⟨i.const_mul _,?_⟩
  rw [integral_const_mul,k,← div_eq_inv_mul]
  exact diagonalSum v n s ms δ hd good

theorem meanSquare (v : Valid P J D) : TendstoInMeasure P (squares J D) atTop 0 := by
  apply localize v.H v.R _ v.sub v.meas v.small abs abs_nonneg
  · intro ε he
    exact ⟨ε,he,fun _ hx => hx⟩
  intro n s ms δ hd good
  have hn (w : Ω) : 0 ≤ squares J D n w := by unfold squares; positivity
  simp only [fun w => abs_of_nonneg (hn w)]
  simp only [squares,sq]
  have k := fun i hi => (v.moment n i hi i hi).integrableOn (s:=s)
  refine ⟨(integrable_finsetSum _ k).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ k]
  exact diagonalSum v n s ms δ hd good

end
end TopicsSampling.Fold
