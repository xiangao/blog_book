import TopicsLean.Firth

namespace TopicsLean.Firth
open Real Logit LogOdds BernoulliFit Finset Filter Topology
noncomputable section

def line (x : ℝ) (b : ℝ × ℝ) := b.1 + b.2*x

/-- A pair of distinct predictors determines both coefficients. -/
theorem escape {x y : ℝ} (h : x ≠ y) (R : ℝ) :
    ∀ᶠ b in cocompact (ℝ × ℝ), R < |line x b| ∨ R < |line y b| := by
  let f := fun p : ℝ × ℝ => (p.1-(p.1-p.2)/(x-y)*x,(p.1-p.2)/(x-y))
  have cf : Continuous f := by unfold f; fun_prop
  have e (b : ℝ × ℝ) : f (line x b,line y b) = b := by
    have ne := sub_ne_zero.mpr h
    unfold f line
    ext <;> simp only <;> field_simp <;> ring
  have k := (isCompact_Icc (a:=-R) (b:=R)).prod (isCompact_Icc (a:=-R) (b:=R))
  filter_upwards [(k.image cf).compl_mem_cocompact] with b hb
  by_contra! bad
  exact hb ⟨(line x b,line y b),⟨abs_le.mp bad.1,abs_le.mp bad.2⟩,e b⟩

theorem tails (z : ℝ) : density z ≤ 1 ∧ |z| * density z ≤ 1 := by
  obtain ⟨hp,hq⟩ := interior z
  have le : density z ≤ prob z :=
    mul_le_of_le_one_right hp.le (by linarith)
  refine ⟨le.trans hq.le,?_⟩
  rcases le_total z 0 with a|a
  · rw [abs_of_nonpos a]
    refine (mul_le_mul_of_nonneg_left le (neg_nonneg.mpr a)).trans ?_
    rw [prob,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith [add_one_le_exp (-z)]
  rw [abs_of_nonneg a]
  have l : density z ≤ 1-prob z := mul_le_of_le_one_left (by linarith) hq.le
  refine (mul_le_mul_of_nonneg_left l a).trans ?_
  have u : 1-prob z = 1/(1+exp z) := by
    rw [prob,exp_neg]
    have := exp_pos z
    field_simp
    ring
  rw [u,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [add_one_le_exp z]

theorem vanish {x y : ℝ} (h : x ≠ y) :
    Tendsto (fun b => density (line x b) * density (line y b))
      (cocompact (ℝ × ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have bound (u v : ℝ) (a : 1/ε < |u|) : density u * density v < ε := by
    have l := (div_lt_iff₀ he).mp a
    have p : 0 < |u| := lt_trans (by positivity) a
    refine (mul_le_of_le_one_right (positive u).le (tails v).1).trans_lt ?_
    exact lt_of_mul_lt_mul_left ((tails u).2.trans_lt l) p.le
  filter_upwards [escape h (1/ε)] with b hb
  rw [Real.dist_eq,sub_zero,abs_of_pos (mul_pos (positive _) (positive _))]
  rcases hb with k|k
  · exact bound _ _ k
  rw [mul_comm]
  exact bound _ _ k

variable {I : Type*} [Fintype I]

theorem singular (x : I → ℝ) :
    Tendsto (fun b => det x (fun i => line (x i) b))
      (cocompact (ℝ × ℝ)) (𝓝 0) := by
  simp_rw [pairs]
  have h (i j : I) : Tendsto (fun b =>
      density (line (x i) b)*density (line (x j) b)*(x i-x j)^2 / 2)
      (cocompact (ℝ × ℝ)) (𝓝 0) := by
    by_cases e : x i = x j
    · simp [e]
    simpa using ((vanish e).mul_const ((x i-x j)^2)).div_const 2
  simpa using tendsto_finset_sum univ (fun i _ =>
    tendsto_finset_sum univ (fun j _ => h i j))

/-- The log determinant forces a finite maximum even when every
    response is zero. This argument does not give uniqueness. -/
theorem attained (x y : I → ℝ) (h : ∃ i j, x i ≠ x j)
    (hy : ∀ i, y i = 0 ∨ y i = 1) :
    ∃ b : ℝ × ℝ, ∀ c : ℝ × ℝ, penalized x y (fun i => line (x i) c) ≤
      penalized x y (fun i => line (x i) b) := by
  let f := fun b i => line (x i) b
  have c (i : I) : Continuous (fun b => density (f b i)) :=
    (continuous_iff_continuousAt.mpr (fun z => (densityDerivative z).continuousAt)).comp
      (show Continuous (fun b => f b i) by unfold f line; fun_prop)
  have cd : Continuous (fun b => det x (f b)) := by unfold det; fun_prop
  have cl (i : I) : Continuous (fun b => loss (y i) (f b i)) :=
    (continuous_iff_continuousAt.mpr (fun z => (BernoulliFit.score (y i) z).continuousAt)).comp
      (show Continuous (fun b => f b i) by unfold f line; fun_prop)
  have cp : Continuous (fun b => penalized x y (f b)) :=
    ((cd.log fun b => (rank _ _ h).ne').div_const 2).sub (continuous_finset_sum _ fun i _ => cl i)
  apply cp.exists_forall_ge' 0
  have t := Real.tendsto_log_nhdsNE_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (singular x)
      (Eventually.of_forall fun b => (rank x (f b) h).ne'))
  filter_upwards [t.eventually (eventually_le_atBot (2*penalized x y (f 0)))] with b hb
  have n : 0 ≤ objective y (f b) := by
    apply sum_nonneg
    intro i _
    rw [likelihood]
    obtain ⟨p,q⟩ := interior (f b i)
    rcases hy i with e|e <;> simp only [e,zero_mul,one_mul,sub_zero,sub_self,
      zero_add,add_zero,Left.nonneg_neg_iff]
    · exact log_nonpos (by linarith) (by linarith)
    exact log_nonpos p.le q.le
  change log (det x (f b)) ≤ _ at hb
  change log (det x (f b))/2 - objective y (f b) ≤ _
  linarith

end
end TopicsLean.Firth
