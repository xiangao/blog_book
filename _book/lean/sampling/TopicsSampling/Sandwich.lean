module
public import TopicsSampling.LinearScore

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TopicsSampling.LinearScore
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def gap (V W : E →L[ℝ] ℝ) (a b : E) := ‖V-W‖ + ‖V‖ * ‖a-b‖
noncomputable def size (b : E) (z : Row E) := ‖score b z‖ + ‖z.2‖

theorem bound (V W : E →L[ℝ] ℝ) (a b : E) (z : Row E) :
    |(V (score a z))^2 - (W (score b z))^2| ≤
      gap V W a b * (gap V W a b + 2*‖W‖) * (size b z)^2 := by
  have diff : V (score a z) - W (score b z) =
      (V-W) (score b z) - V (z.2 (a-b)) := by
    simp only [score,sub_apply,map_sub]
    abel
  have h : |V (score a z) - W (score b z)| ≤ gap V W a b * size b z := by
    rw [diff,← Real.norm_eq_abs]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((V-W).le_opNorm _) ((V.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (z.2.le_opNorm _) (norm_nonneg V)))).trans ?_
    unfold gap size
    rw [add_mul,mul_right_comm ‖V‖ ‖a-b‖,mul_assoc]
    gcongr
    all_goals simp
  have w : |W (score b z)| ≤ ‖W‖ * size b z := by
    rw [← Real.norm_eq_abs]
    exact (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
  rw [sq_sub_sq,abs_mul,show gap V W a b * (gap V W a b + 2*‖W‖) * (size b z)^2 =
    ((gap V W a b + 2*‖W‖) * size b z) * (gap V W a b * size b z) by ring]
  refine mul_le_mul ?_ h (abs_nonneg _) (by unfold gap size; positivity)
  have e := abs_add_le (V (score a z) - W (score b z)) (2 * W (score b z))
  rw [show V (score a z) - W (score b z) + 2 * W (score b z) =
    V (score a z) + W (score b z) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
  linarith

theorem meanBound (X : ℕ → Ω → Row E) (V W : E →L[ℝ] ℝ) (a b : E) (n : ℕ) (ω : Ω) :
    ‖meat X V a n ω - meat X W b n ω‖ ≤
      gap V W a b * (gap V W a b + 2*‖W‖) * Ratio.avg X (fun z => (size b z)^2) n ω := by
  unfold meat Ratio.avg
  rw [Real.norm_eq_abs,← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    ← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => bound V W a b (X i ω))) (Nat.cast_nonneg n)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Row E} {J : (E →L[ℝ] E)ˣ} {b : E}

omit [IsProbabilityMeasure P] in
theorem sandwichMeas (reg : Regular P X b J) (D : E →L[ℝ] ℝ) (n : ℕ) :
    AEMeasurable (sandwich D X n) P := by
  have c : Continuous (fun t : Row E × E × (E →L[ℝ] ℝ) => (t.2.2 (score t.2.1 t.1))^2) := by
    unfold score
    fun_prop
  apply AEMeasurable.div_const
  apply Finset.aemeasurable_fun_sum
  intro i _
  exact c.measurable.comp_aemeasurable ((reg.identical i).aemeasurable_fst.prodMk
    ((fitMeas reg n).prodMk (weightMeas reg D n)))

theorem consistent (reg : Regular P X b J) (D : E →L[ℝ] ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sandwich D X n ω) atTop
      (𝓝 (∫ ω, (D.comp J.inv (score b (X 0 ω)))^2 ∂P)) := by
  let W := D.comp J.inv
  have m : Measurable (fun z : Row E => (size b z)^2) := by unfold size score; fun_prop
  have f : Measurable (fun z : Row E => (W (score b z))^2) := by unfold score; fun_prop
  have e := Ratio.average reg.independent reg.identical m
    (reg.moment.norm.add reg.design.norm).integrable_sq
  have p := Ratio.average reg.independent reg.identical f
    (reg.moment.continuousLinearMap_comp W).integrable_sq
  filter_upwards [e,p,limits reg D] with ω he hp hl
  have g := (hl.2.2.sub_const W).norm.add (hl.2.2.norm.mul (hl.2.1.sub_const b).norm)
  simp only [← show W = D.comp J.inv from rfl, sub_self,norm_zero,mul_zero,add_zero] at g
  have h := (g.mul (g.add_const (2*‖W‖))).mul he
  rw [zero_mul,zero_mul] at h
  have l : Tendsto (fun n => sandwich D X n ω - meat X W b n ω) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => meanBound X _ W _ b n ω) h
  simpa only [meat,sub_add_cancel,zero_add] using l.add hp

end TopicsSampling.LinearScore
