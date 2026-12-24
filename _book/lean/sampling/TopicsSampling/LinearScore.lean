module
public import TopicsSampling.FitLaw

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TopicsSampling.LinearScore

/-- One observation is an entire independent cluster. The first component
    is the sum of instrument times outcome, the second the sum of instrument
    times regressor transpose. OLS uses the regressor as instrument. -/
abbrev Row (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × (E →L[ℝ] E)

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def score (b : E) (z : Row E) := z.1 - z.2 b

noncomputable def gram (X : ℕ → Ω → Row E) (n : ℕ) (ω : Ω) :=
  (n:ℝ)⁻¹ • ∑ i ∈ range n, (X i ω).2

noncomputable def fit (X : ℕ → Ω → Row E) (n : ℕ) (ω : Ω) :=
  (Ring.inverse (gram X n ω)) ((n:ℝ)⁻¹ • ∑ i ∈ range n, (X i ω).1)

noncomputable def weight (D : E →L[ℝ] ℝ) (X : ℕ → Ω → Row E) (n : ℕ) (ω : Ω) :=
  D.comp (Ring.inverse (gram X n ω))

noncomputable def meat (X : ℕ → Ω → Row E) (D : E →L[ℝ] ℝ)
    (b : E) (n : ℕ) (ω : Ω) :=
  Ratio.avg X (fun z => (D (score b z))^2) n ω

noncomputable def sandwich (D : E →L[ℝ] ℝ) (X : ℕ → Ω → Row E) (n : ℕ) (ω : Ω) :=
  meat X (weight D X n ω) (fit X n ω) n ω

theorem expansion (X : ℕ → Ω → Row E) (b : E) (n : ℕ) (ω : Ω)
    (hu : IsUnit (gram X n ω)) :
    fit X n ω - b = (Ring.inverse (gram X n ω))
      ((n:ℝ)⁻¹ • ∑ i ∈ range n, score b (X i ω)) := by
  have eq : (n:ℝ)⁻¹ • (∑ i ∈ range n, (X i ω).2 b) = gram X n ω b := by
    rw [gram,smul_apply,sum_apply]
  simp only [score,sum_sub_distrib,smul_sub,eq,map_sub]
  rw [← mul_apply_eq_comp,Ring.inverse_mul_cancel _ hu,one_apply_eq_self]
  rfl

theorem scaled (X : ℕ → Ω → Row E) (b : E) (D : E →L[ℝ] ℝ) (n : ℕ) (ω : Ω)
    (hu : IsUnit (gram X n ω)) :
    Real.sqrt n * (D (fit X n ω) - D b) =
      weight D X n ω ((Real.sqrt n)⁻¹ • ∑ i ∈ range n, score b (X i ω)) := by
  have h : Real.sqrt n * (n:ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    by_cases hs : Real.sqrt n = 0
    · simp [hs]
    field_simp
  rw [← map_sub,expansion _ _ _ _ hu,weight,ContinuousLinearMap.comp_apply]
  simp only [map_smul,smul_eq_mul,← mul_assoc,h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Row E} {J : (E →L[ℝ] E)ˣ} {b : E}

structure Regular (P : Measure Ω) (X : ℕ → Ω → Row E) (b : E) (J : (E →L[ℝ] E)ˣ) : Prop where
  independent : iIndepFun X P
  identical : ∀ i, IdentDistrib (X i) (X 0) P P
  moment : MemLp (score b ∘ X 0) 2 P
  design : MemLp (fun ω => (X 0 ω).2) 2 P
  zero : ∫ ω, score b (X 0 ω) ∂P = 0
  population : ∫ ω, (X 0 ω).2 ∂P = J.val

omit [IsProbabilityMeasure P] [BorelSpace E] in
theorem inverseMeas (reg : Regular P X b J) (n : ℕ) :
    AEMeasurable (fun ω => Ring.inverse (gram X n ω)) P := by
  apply Logit.measurableInverse.comp_aemeasurable
  have s := Finset.aemeasurable_fun_sum (range n) (fun i _ => (reg.identical i).aemeasurable_fst.snd)
  exact s.const_smul ((n:ℝ)⁻¹)

omit [IsProbabilityMeasure P] in
theorem fitMeas (reg : Regular P X b J) (n : ℕ) : AEMeasurable (fit X n) P := by
  have s := Finset.aemeasurable_fun_sum (range n) (fun i _ => (reg.identical i).aemeasurable_fst.fst)
  have c : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) := by fun_prop
  exact c.measurable.comp_aemeasurable ((inverseMeas reg n).prodMk (s.const_smul ((n:ℝ)⁻¹)))

omit [IsProbabilityMeasure P] [BorelSpace E] in
theorem weightMeas (reg : Regular P X b J) (D : E →L[ℝ] ℝ) (n : ℕ) :
    AEMeasurable (weight D X n) P := by
  have c : Continuous (fun M : E →L[ℝ] E => D.comp M) := by fun_prop
  exact c.measurable.comp_aemeasurable (inverseMeas reg n)

theorem limits (reg : Regular P X b J) (D : E →L[ℝ] ℝ) :
    ∀ᵐ ω ∂P, (∀ᶠ n in atTop, IsUnit (gram X n ω)) ∧
      Tendsto (fun n => fit X n ω) atTop (𝓝 b) ∧
      Tendsto (fun n => weight D X n ω) atTop (𝓝 (D.comp J.inv)) := by
  have ms : Measurable (score b) := by unfold score; fun_prop
  have mg : Measurable (fun x : Row E => x.2) := measurable_snd
  have g := strong_law_ae (fun i ω => (X i ω).2) (reg.design.integrable (by norm_num))
    (fun _ _ h => (reg.independent.comp _ (fun _ => mg)).indepFun h)
    (fun i => (reg.identical i).comp mg)
  have s := strong_law_ae (fun i => score b ∘ X i) (reg.moment.integrable (by norm_num))
    (fun _ _ h => (reg.independent.comp _ (fun _ => ms)).indepFun h)
    (fun i => (reg.identical i).comp ms)
  simp only [Function.comp_apply,reg.zero] at s
  rw [reg.population] at g
  filter_upwards [s,g] with ω hs hg
  have u : ∀ᶠ n in atTop, IsUnit (gram X n ω) := hg.eventually (Units.isOpen.mem_nhds J.isUnit)
  have inv := (NormedRing.inverse_continuousAt J).tendsto.comp hg
  rw [Ring.inverse_unit] at inv
  refine ⟨u,?_,?_⟩
  · have c : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) := by fun_prop
    have gap := ((c.tendsto (J.inv,0)).comp (inv.prodMk_nhds hs)).add_const b
    dsimp only at gap
    rw [map_zero,zero_add] at gap
    apply gap.congr'
    filter_upwards [u] with n hn
    exact (eq_sub_iff_add_eq.mp (expansion X b n ω hn).symm)
  · exact (show Continuous (fun M : E →L[ℝ] E => D.comp M) by fun_prop).continuousAt.tendsto.comp inv

end TopicsSampling.LinearScore
