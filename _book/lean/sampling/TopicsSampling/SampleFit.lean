module
public import TopicsSampling.LocalRoot

@[expose] public section
open MeasureTheory RealInnerProductSpace Finset Filter
open scoped Topology

namespace TopicsSampling.Logit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def gradientAvg (z : ℕ → E × ℝ) (n : ℕ) (a : E) :=
  (n:ℝ)⁻¹ • ∑ i ∈ range n, grad (z i) a

noncomputable def curvatureAvg (z : ℕ → E × ℝ) (n : ℕ) (a c : E) :=
  (n:ℝ)⁻¹ • ∑ i ∈ range n, secant (z i) a c

noncomputable def third (z : ℕ → E × ℝ) (n : ℕ) :=
  (∑ i ∈ range n, ‖(z i).1‖ ^ 3) / (n:ℝ)

theorem sampleExpand (z : ℕ → E × ℝ) (n : ℕ) (a c : E) :
    curvatureAvg z n a c (c-a) = gradientAvg z n c - gradientAvg z n a := by
  simp only [curvatureAvg,gradientAvg,smul_apply,
    sum_apply,expand,sum_sub_distrib,smul_sub]

theorem sampleBound (z : ℕ → E × ℝ) (b : E) (n : ℕ) (a c : E) :
    ‖curvatureAvg z n a c - curvatureAvg z n b b‖ ≤ third z n * (‖a-b‖ + ‖c-b‖) := by
  unfold curvatureAvg third
  rw [← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((norm_sum_le ..).trans (sum_le_sum fun i _ => secantBound (z i) b a c)) (by positivity))
  rw [← sum_mul]
  exact le_of_eq (by ring)

/-- A full rank design at a single coefficient vector rules out multiple
    finite roots, including roots outside the local contraction region. -/
theorem injective (z : ℕ → E × ℝ) (n : ℕ) (b : E)
    (unit : IsUnit (curvatureAvg z n b b)) :
    Function.Injective (gradientAvg z n) := by
  intro c a he
  suffices h : curvatureAvg z n b b (c-a) = 0 by
    have e := congrArg (fun w => (Ring.inverse (curvatureAvg z n b b)) w) h
    simpa only [← mul_apply_eq_comp,Ring.inverse_mul_cancel _ unit,one_apply_eq_self,
      map_zero,sub_eq_zero] using e
  by_cases hn : n = 0
  · simp [curvatureAvg,hn]
  have hs : ∑ i ∈ range n, ⟪grad (z i) c - grad (z i) a,c-a⟫ = 0 := by
    have hh : ⟪gradientAvg z n c - gradientAvg z n a,c-a⟫ = 0 := by rw [he,sub_self,inner_zero_left]
    unfold gradientAvg at hh
    rw [← smul_sub,← sum_sub_distrib,real_inner_smul_left,sum_inner] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  have ht := (sum_eq_zero_iff_of_nonneg (fun i _ => nonnegative (z i) a c)).mp hs
  unfold curvatureAvg
  rw [smul_apply,sum_apply]
  have e (i) (hi : i ∈ range n) : secant (z i) b b (c-a) = 0 := by
    rw [secantApply,equalIndex _ _ _ (ht i hi),mul_zero,zero_smul]
  rw [sum_eq_zero e,smul_zero]

/-- A measurable fitting rule can use a fallback when there is no
    finite root. Whenever a root exists it must return a root. -/
def solves (z : ℕ → E × ℝ) (a : ℕ → E) :=
  ∀ n, (∃ y, gradientAvg z n y = 0) → gradientAvg z n (a n) = 0

variable [CompleteSpace E]

theorem consistentFit (z : ℕ → E × ℝ) (a : ℕ → E) (b : E)
    (J : (E →L[ℝ] E)ˣ) (l : ℝ) (fit : solves z a)
    (G : Tendsto (fun n => gradientAvg z n b) atTop (𝓝 0))
    (H : Tendsto (fun n => curvatureAvg z n b b) atTop (𝓝 J.val))
    (L : Tendsto (third z) atTop (𝓝 l)) :
    (∀ᶠ n in atTop, ∃! y, gradientAvg z n y = 0) ∧ Tendsto a atTop (𝓝 b) := by
  have near := Root.nearby _ _ J b _ l (sampleExpand z) (sampleBound z b)
    (by intro n; unfold third; positivity) G H L
  have units : ∀ᶠ n in atTop, IsUnit (curvatureAvg z n b b) :=
    H.eventually (Units.isOpen.mem_nhds J.isUnit)
  constructor
  · filter_upwards [near 1 one_pos,units] with n h u
    obtain ⟨y,_,hy⟩ := h
    exact ⟨y,hy,fun w hw => injective z n b u (hw.trans hy.symm)⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [near ε he,units] with n h u
    obtain ⟨y,hy,root⟩ := h
    rw [injective z n b u ((fit n ⟨y,root⟩).trans root.symm)]
    exact hy

end TopicsSampling.Logit
