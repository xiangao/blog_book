module
public import TopicsSampling.HistoryLaw
public import TopicsSampling.GaussianRatio

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
namespace TopicsSampling.Proxy

variable {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U Z : MeasurableSpace Ω} {E : Set Ω} {f g : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Conditioning preserves local equality on an event known under
    the conditioning information. -/
theorem localEq (s : MeasurableSet[Z] E) (i : Integrable f P) (j : Integrable g P)
    (eq : ∀ᵐ w ∂P, w ∈ E → f w = g w) :
    ∀ᵐ w ∂P, w ∈ E → P[f | Z] w = P[g | Z] w := by
  have e : E.indicator f =ᵐ[P] E.indicator g := by
    filter_upwards [eq] with w hw
    by_cases he : w ∈ E <;> simp [he, hw]
  have a := (condExp_indicator i s).symm.trans ((condExp_congr_ae e).trans (condExp_indicator j s))
  filter_upwards [a] with w hw he
  simpa [he] using hw

/-- U includes the baseline covariates and hidden confounder. Z includes
    treatment, baseline covariates and exposure proxy. E is A=a. Y is
    observed, V is the potential outcome at a and H is h(a,W).
    Completeness is needed only for a class containing the latent gap. -/
theorem discrete (hu : U ≤ M) (hz : Z ≤ M) (e : MeasurableSet[Z] E)
    (Y V H : Ω → ℝ) (i : Integrable Y P) (j : Integrable V P) (_ih : Integrable H P)
    (support : ∀ᵐ w ∂P, 0 < P[E.indicator (fun _ => (1:ℝ)) | U] w)
    (consistency : ∀ᵐ w ∂P, w ∈ E → Y w = V w)
    (exchange : ∀ᵐ w ∂P, w ∈ E → P[V | U ⊔ Z] w = P[V | U] w)
    (proxy : ∀ᵐ w ∂P, w ∈ E → P[H | U ⊔ Z] w = P[H | U] w)
    (bridge : ∀ᵐ w ∂P, w ∈ E → P[Y | Z] w = P[H | Z] w)
    (C : Set (Ω → ℝ)) (gap : P[V | U] - P[H | U] ∈ C)
    (complete : ∀ g ∈ C, StronglyMeasurable[U] g → Integrable g P →
      (∀ᵐ w ∂P, w ∈ E → P[g | Z] w = 0) → ∀ᵐ w ∂P, w ∈ E → g w = 0) :
    (∫ w, V w ∂P) = ∫ w, H w ∂P := by
  have trans (F : Ω → ℝ) (h : ∀ᵐ w ∂P, w ∈ E → P[F | U ⊔ Z] w = P[F | U] w) :
      ∀ᵐ w ∂P, w ∈ E → P[P[F | U] | Z] w = P[F | Z] w := by
    filter_upwards [localEq (M:=M) (P:=P) e integrable_condExp integrable_condExp h,
      condExp_condExp_of_le (f:=F) (μ:=P) le_sup_right (sup_le hu hz)] with w a b hw
    exact (a hw).symm.trans b
  have h := complete _ gap (stronglyMeasurable_condExp.sub stronglyMeasurable_condExp)
    (integrable_condExp.sub integrable_condExp) (by
      filter_upwards [trans V exchange,trans H proxy,bridge,localEq (M:=M) (P:=P) e i j consistency,
        condExp_sub (μ:=P) (f:=P[V | U]) (g:=P[H | U]) integrable_condExp integrable_condExp Z]
        with w a b c d k hw
      rw [k,Pi.sub_apply,a hw,b hw,← d hw,c hw,sub_self])
  have all := History.support (M:=M) (H:=U) (P:=P) (f:=P[V | U]) (g:=P[H | U])
    (s:=univ) (hz _ e) stronglyMeasurable_condExp stronglyMeasurable_condExp
    integrable_condExp integrable_condExp
    (by filter_upwards [support] with w hw _; exact hw)
    (by filter_upwards [h] with w hw he; exact sub_eq_zero.mp (hw he))
  rw [← integral_condExp (μ:=P) (f:=V) hu, ← integral_condExp (μ:=P) (f:=H) hu]
  apply integral_congr_ae
  filter_upwards [all] with w hw
  exact hw (mem_univ _)

/-- First condition on observed and latent variables, then on the
    observed variables. The latent regression need not be linear. -/
theorem reduced {L : MeasurableSpace Ω} (sub : Z ≤ L) (top : L ≤ M)
    (b X Y : Ω → ℝ) (c : ℝ) (ib : Integrable b P) (ix : Integrable X P)
    (_iy : Integrable Y P) (mb : StronglyMeasurable[Z] b) (reg : P[Y | L] =ᵐ[P] b + c • X) :
    P[Y | Z] =ᵐ[P] b + c • P[X | Z] := by
  have a := condExp_add ib (ix.smul c) Z
  rw [condExp_of_stronglyMeasurable (sub.trans top) mb ib] at a
  exact (condExp_condExp_of_le sub top).symm.trans ((condExp_congr_ae reg).trans
    (a.trans (EventuallyEq.rfl.add (condExp_smul c X Z))))

/-- Chapter 33 equations 4, 5 and 7. In the last equality the latent
    regression cancels, provided the proxy loading is nonzero. -/
theorem twoStage {L : MeasurableSpace Ω} (sub : Z ≤ L) (top : L ≤ M)
    (A X W Y : Ω → ℝ) (a b c d e : ℝ) (ia : Integrable A P) (ix : Integrable X P)
    (ma : StronglyMeasurable[Z] A) (iy : Integrable Y P) (iw : Integrable W P)
    (outcome : P[Y | L] =ᵐ[P] (fun w => a+b*A w) + c • X)
    (proxy : P[W | L] =ᵐ[P] (fun _ => d) + e • X) (rank : e ≠ 0) :
    ∀ᵐ w ∂P, P[Y | Z] w = a+b*A w+c*P[X | Z] w ∧
      P[W | Z] w = d+e*P[X | Z] w ∧
      P[Y | Z] w = a-(c/e)*d+b*A w+(c/e)*P[W | Z] w := by
  have i : Integrable (fun w => a+b*A w) P := (integrable_const _).add (ia.const_mul b)
  have m : StronglyMeasurable[Z] (fun w => a+b*A w) :=
    stronglyMeasurable_const.add (stronglyMeasurable_const.mul ma)
  have j := reduced (M:=M) sub top _ X Y c i ix iy m outcome
  have k := reduced (M:=M) sub top _ X W e (integrable_const d) ix iw stronglyMeasurable_const proxy
  filter_upwards [j,k] with w h g
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h g
  exact ⟨h,g,by rw [h,g]; field_simp; ring⟩

/-- Conditional on the other variables, let the two fitted proxy slopes
    be D and R+cD, where D and R are independent nondegenerate normals.
    Even a large signal-to-noise ratio does not give an absolute moment
    to the ratio-adjusted effect. -/
theorem noMean (m z a b c : ℝ) {v u : NNReal} (hv : v ≠ 0) (hu : u ≠ 0)
    (hb : b ≠ 0) :
    ¬ Integrable (fun p : ℝ × ℝ => a-b*((p.2+c*p.1)/p.1))
      ((gaussianReal m v).prod (gaussianReal z u)) := by
  intro i
  apply Bartik.productRatio m z c hv hu
  refine (((integrable_const a).sub i).div_const b).congr ?_
  filter_upwards with p
  simp only [Pi.sub_apply,sub_sub_cancel,mul_div_cancel_left₀ _ hb]

end TopicsSampling.Proxy
