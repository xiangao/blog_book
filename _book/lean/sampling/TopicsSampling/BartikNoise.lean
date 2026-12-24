module
public import TopicsSampling.GaussianRatio

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace TopicsSampling.Bartik
noncomputable section
open TopicsSampling.Kalman

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : I → Ω → ℝ}
  (ind : iIndepFun X P) (g : ∀ i, HasGaussianLaw (X i) P)
  {v : ℝ} (var : ∀ i, Var[X i;P] = v)

omit [IsProbabilityMeasure P] in
include ind g in
theorem scoreLaw (d h : I → ℝ) (m : ℝ) :
    HasGaussianLaw (fun w => (lin d X w + m,lin h X w)) P := by
  let L : (I → ℝ) →L[ℝ] (ℝ × ℝ) :=
    { toFun := fun x => (∑ i, d i * x i, ∑ i, h i * x i)
      map_add' := by intros; ext <;> simp [mul_add,sum_add_distrib]
      map_smul' := by intros; ext <;> simp [← mul_sum,mul_left_comm]
      cont := by fun_prop }
  let Y := fun w => (lin d X w,lin h X w)
  have gy : HasGaussianLaw Y P := (ind.hasGaussianLaw g).map L
  have e : (fun w => (lin d X w + m,lin h X w)) = (fun p => p + (m,(0:ℝ))) ∘ Y :=
    by ext <;> simp [Y]
  rw [e]
  have := gy.isGaussian_map
  exact ⟨(measurable_add_const _).comp_aemeasurable gy.aemeasurable,by
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) gy.aemeasurable]
    infer_instance⟩

include ind g var in
theorem scoreCov (d h : I → ℝ) :
    cov[lin d X,lin h X;P] = v * ∑ i, d i * h i := by
  classical
  have ma (a : I → ℝ) (i) := (g i).memLp_two.const_mul (a i)
  have mb : MemLp (lin h X) 2 P := memLp_finsetSum _ fun i _ => ma h i
  have diag (i) : cov[X i,lin h X;P] = h i * v := by
    unfold lin
    rw [covariance_fun_sum_right (ma h) (g i).memLp_two,sum_eq_single i]
    · rw [covariance_const_mul_right,covariance_self (g i).aemeasurable,var]
    · intro j _ ne
      rw [covariance_const_mul_right,(ind.indepFun ne.symm).covariance_eq_zero
        (g i).memLp_two (g j).memLp_two,mul_zero]
    · simp
  rw [show lin d X = (fun w => ∑ i, d i * X i w) by rfl,
    covariance_fun_sum_left (ma d) mb,mul_sum]
  exact sum_congr rfl fun i _ => by rw [covariance_const_mul_left,diag];ring

omit [IsProbabilityMeasure P] in
include g in
theorem scoreMean (zero : ∀ i, ∫ w, X i w ∂P = 0) (h : I → ℝ) :
    ∫ w, lin h X w ∂P = 0 := by
  unfold lin
  rw [integral_finsetSum _ fun i _ => (g i).integrable.const_mul (h i)]
  simp [integral_const_mul,zero]

include ind g var in
theorem scoreVar (d : I → ℝ) (m : ℝ) :
    Var[fun w => lin d X w + m;P] = v * ∑ i, d i ^ 2 := by
  have hd : HasGaussianLaw (lin d X) P := (scoreLaw ind g d d 0).snd
  rw [variance_add_const hd.aemeasurable.aestronglyMeasurable,
    ← covariance_self hd.aemeasurable,scoreCov ind g var]
  simp [sq]

theorem scoreGap (d h : I → ℝ) (cross : ∑ i, d i * h i = ∑ i, h i ^ 2)
    (diff : ∃ i, d i ≠ h i) :
    ∑ i, h i ^ 2 < ∑ i, d i ^ 2 := by
  obtain ⟨i,hi⟩ := diff
  have p : 0 < ∑ i, (d i - h i)^2 := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,mem_univ i,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum,cross] at p
  linarith

include ind g var in
theorem scoreConditions (d h : I → ℝ) (m : ℝ) (hv : 0 < v)
    (nz : ∃ i, h i ≠ 0) (cross : ∑ i, d i * h i = ∑ i, h i ^ 2)
    (diff : ∃ i, d i ≠ h i) :
    let F := fun w => lin d X w + m
    let H := lin h X
    0 < Var[H;P] ∧ Var[H;P] < Var[F;P] ∧ cov[F,H;P] = Var[H;P] := by
  obtain ⟨i,hi⟩ := nz
  have hd : HasGaussianLaw (lin d X) P := (scoreLaw ind g d d 0).snd
  have vh := scoreVar ind g var h 0
  simp only [add_zero] at vh
  dsimp only
  rw [vh,scoreVar ind g var,covariance_add_const_left hd.integrable,scoreCov ind g var,cross]
  exact ⟨mul_pos hv (sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩),
    mul_lt_mul_of_pos_left (scoreGap d h cross diff) hv, rfl⟩

variable {L K : Type*} [Fintype L] [Fintype K] [Nonempty K]

def exposure (b : L → ℝ) (W : L → K → ℝ) (i : L × K) := b i.1 * W i.1 i.2
def common (b : L → ℝ) (i : L × K) := b i.1 / Fintype.card K

theorem loadings (b : L → ℝ) (W : L → K → ℝ)
    (s : ∀ l, ∑ k, W l k = 1) :
    (∑ i, exposure b W i * common b i) = ∑ i : L × K, common b i ^ 2 := by
  have kn : (Fintype.card K : ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  simp only [exposure,common,← sum_mul,← mul_sum,s,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem scale (b : L → ℝ) :
    (∑ i : L × K, common b i ^ 2) = (∑ l, b l ^ 2) / Fintype.card K := by
  have kn : (Fintype.card K : ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun l _ => ?_
  simp only [common,sum_const,card_univ,nsmul_eq_mul]
  field_simp

/-- Condition on the national shocks and both sets of shares. Each row
    indexes a location and period. Local noise is independent across
    all rows and industries. The mean first stage m is unrestricted. -/
theorem simulation {E : L × K → Ω → ℝ} (indep : iIndepFun E P)
    (law : ∀ i, HasGaussianLaw (E i) P) (same : ∀ i, Var[E i;P] = v)
    (hv : 0 < v) (b : L → ℝ) (W : L → K → ℝ) (m : ℝ)
    (s : ∀ l, ∑ k, W l k = 1)
    (vary : ∃ l k, b l ≠ 0 ∧ W l k ≠ 1 / (Fintype.card K : ℝ)) :
    ¬ Integrable (fun w => lin (common b) E w / (lin (exposure b W) E w + m)) P := by
  obtain ⟨l,k,bl,ne⟩ := vary
  have nz : ∃ i : L × K, common b i ≠ 0 := ⟨(l,k),div_ne_zero bl (by positivity)⟩
  have diff : ∃ i, exposure b W i ≠ common b i := by
    refine ⟨(l,k),?_⟩
    change b l * W l k ≠ b l / Fintype.card K
    rw [← mul_one_div]
    exact mt (mul_left_cancel₀ bl) ne
  obtain ⟨h1,h2,h3⟩ := scoreConditions indep law same _ _ m hv nz (loadings b W s) diff
  exact noMean (scoreLaw indep law _ _ m) h1 h2 h3

omit [Nonempty K] in
/-- One location-period with fixed current shares. Employment noise
    shares the whole wage disturbance, whatever the share vector. -/
theorem localCov {E : K → Ω → ℝ} (indep : iIndepFun E P)
    (law : ∀ i, HasGaussianLaw (E i) P) (same : ∀ i, Var[E i;P] = v)
    (W : K → ℝ) (s : ∑ k, W k = 1) (r : ℝ) :
    cov[fun w => lin W E w + r,lin (fun _ => 1 / (Fintype.card K : ℝ)) E;P] =
      v / Fintype.card K := by
  have hl : HasGaussianLaw (lin W E) P := (scoreLaw indep law W W 0).snd
  rw [covariance_add_const_left hl.integrable,scoreCov indep law same,
    ← sum_mul,s,one_mul,mul_one_div]

omit [Nonempty K] in
theorem firstStage (b : L → ℝ) (W g E : L → K → ℝ) :
    (∑ l, b l * ∑ k, W l k * (g l k + E l k)) =
      (∑ i, exposure b W i * E i.1 i.2) + ∑ l, b l * ∑ k, W l k * g l k := by
  rw [Fintype.sum_prod_type]
  simp only [mul_add,sum_add_distrib,mul_sum,exposure,mul_assoc,add_comm]

omit [Nonempty K] in
theorem numerator (b : L → ℝ) (E : L → K → ℝ) :
    (∑ l, b l * ((∑ k, E l k) / (Fintype.card K : ℝ))) =
      ∑ i : L × K, common b i * E i.1 i.2 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  simp only [common]
  rw [← mul_sum,div_mul_eq_mul_div,mul_div_assoc]

end
end TopicsSampling.Bartik
