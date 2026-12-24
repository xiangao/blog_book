import TopicsLean.LogOdds

namespace TopicsLean.BernoulliFit
open Finset Real Logit LogOdds

/-- Chapter 2, lines 36–70. The loss is minus the Bernoulli
    log likelihood, extended affinely to fractional responses. -/
noncomputable def loss (y z : ℝ) := log (1 + exp z) - y * z

theorem likelihood (y z : ℝ) :
    loss y z = -(y * log (prob z) + (1-y)*log (1-prob z)) := by
  have hz := exp_pos z
  have h₁ : prob z = exp z / (1+exp z) := by
    unfold prob
    rw [exp_neg]
    field_simp
    ring
  have h₂ : 1 - prob z = 1 / (1+exp z) := by
    rw [h₁]
    field_simp
  unfold loss
  rw [h₂,h₁, log_div hz.ne' (by positivity),log_div one_ne_zero (by positivity),
    log_exp, log_one]
  ring

theorem score (y z : ℝ) : HasDerivAt (loss y) (prob z - y) z := by
  have h := ((Real.hasDerivAt_exp z).const_add 1).log (by positivity)
  convert h.sub ((hasDerivAt_id' z).const_mul y) using 1
  · unfold prob
    rw [exp_neg]
    have hz := exp_pos z
    field_simp
    ring

/-- Expected conditional score in a direction and its conditional
    second moment under the stated Bernoulli mean. -/
theorem information (z d : ℝ) :
    prob z * ((prob z-1)*d) + (1-prob z)*(prob z*d) = 0 ∧
    prob z * ((prob z-1)*d)^2 + (1-prob z)*(prob z*d)^2 = density z * d^2 := by
  unfold density
  constructor <;> ring

theorem tangent (y z w : ℝ) (hne : z ≠ w) :
    loss y z + (prob z-y)*(w-z) < loss y w := by
  have hc : Continuous (loss y) :=
    continuous_iff_continuousAt.mpr (fun x => (score y x).continuousAt)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c,⟨l,_⟩,e⟩ := exists_hasDerivAt_eq_slope (loss y) (fun t => prob t-y) h
      hc.continuousOn (fun x _ => score y x)
    have ht := (eq_div_iff (sub_pos.mpr h).ne').mp e
    linarith [mul_lt_mul_of_pos_right (increasing l) (sub_pos.mpr h)]
  · obtain ⟨c,⟨_,r⟩,e⟩ := exists_hasDerivAt_eq_slope (loss y) (fun t => prob t-y) h
      hc.continuousOn (fun x _ => score y x)
    have ht := (eq_div_iff (sub_pos.mpr h).ne').mp e
    linarith [mul_lt_mul_of_pos_right (increasing r) (sub_pos.mpr h)]

theorem population (z w : ℝ) (hne : z ≠ w) :
    loss (prob z) z < loss (prob z) w := by
  simpa using tangent (prob z) z w hne

variable {I : Type*} [Fintype I]

noncomputable def objective (y z : I → ℝ) := ∑ i, loss (y i) (z i)

theorem directional (y z d : I → ℝ) (s : ℝ) :
    HasDerivAt (fun t => objective y (fun i => z i + t * d i))
      (∑ i, (prob (z i + s * d i) - y i) * d i) s := by
  unfold objective
  apply HasDerivAt.sum
  intro i _
  simpa only [Function.comp_def,one_mul] using (score (y i) (z i + s*d i)).comp s
    (((hasDerivAt_id' s).mul_const (d i)).const_add (z i))

theorem curvature (y z d : I → ℝ) (s : ℝ) :
    HasDerivAt (fun t => ∑ i, (prob (z i + t * d i) - y i) * d i)
      (∑ i, density (z i + s * d i) * (d i)^2) s := by
  apply HasDerivAt.sum
  intro i _
  have h := (probabilityDerivative (z i+s*d i)).comp s
    (((hasDerivAt_id' s).mul_const (d i)).const_add (z i))
  simpa only [Function.comp_def,sq,mul_assoc,one_mul] using ((h.sub_const (y i)).mul_const (d i))

theorem informationPositive (z d : I → ℝ) (h : ∃ i, d i ≠ 0) :
    0 < ∑ i, density (z i) * (d i)^2 := by
  obtain ⟨i,hi⟩ := h
  exact sum_pos' (fun j _ => mul_nonneg (positive _).le (sq_nonneg _))
    ⟨i,mem_univ i,mul_pos (positive _) (sq_pos_of_ne_zero hi)⟩

/-- Any design, with or without redundant columns. The index set S
    can encode any affine constraints on the fitted linear predictor. -/
theorem stationary (S : Set (I → ℝ)) (y z : I → ℝ)
    (h : ∀ w ∈ S, ∑ i, (prob (z i)-y i)*(w i-z i) = 0)
    (w : I → ℝ) (hw : w ∈ S) (ne : z ≠ w) :
    objective y z < objective y w := by
  have diff : ∃ i, z i ≠ w i := Function.ne_iff.mp ne
  obtain ⟨i, hi⟩ := diff
  calc
    _ = ∑ j, (loss (y j) (z j) + (prob (z j)-y j)*(w j-z j)) := by
      rw [sum_add_distrib,h w hw,add_zero]
      rfl
    _ < _ := by
      refine sum_lt_sum ?_ ⟨i,mem_univ i,tangent _ _ _ hi⟩
      intro j _
      by_cases e : z j = w j
      · simp [e]
      · exact (tangent _ _ _ e).le

/-- Complete separation rules out any finite minimum. Each ascent
    along d strictly improves the likelihood. -/
theorem separated [Nonempty I] (y z d : I → ℝ)
    (sep : ∀ i, (y i = 1 ∧ 0 < d i) ∨ (y i = 0 ∧ d i < 0)) :
    objective y (z+d) < objective y z := by
  have hc : Continuous (fun t => objective y (fun i => z i+t*d i)) :=
    continuous_iff_continuousAt.mpr fun s => (directional y z d s).continuousAt
  obtain ⟨c,_,e⟩ := exists_hasDerivAt_eq_slope _ _ (show (0:ℝ)<1 by norm_num)
    hc.continuousOn (fun x _ => directional y z d x)
  have neg : ∑ i, (prob (z i+c*d i)-y i)*d i < 0 := by
    apply sum_neg _ univ_nonempty
    intro i _
    rcases sep i with ⟨h,t⟩|⟨h,t⟩
    · rw [h]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (interior _).2) t
    · rw [h,sub_zero]
      exact mul_neg_of_pos_of_neg (interior _).1 t
  rw [e] at neg
  simpa [Pi.add_def] using neg

end TopicsLean.BernoulliFit
