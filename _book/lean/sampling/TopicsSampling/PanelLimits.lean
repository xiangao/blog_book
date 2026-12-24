module
public import TopicsSampling.ClusterTest
public import TopicsSampling.CellLimit

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TopicsSampling.Panel

variable {S Ω T : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → S} [Fintype T] [Nonempty T]

noncomputable def mean (x : T → ℝ) := (∑ t, x t) / Fintype.card T
noncomputable def dx (x : S → T → ℝ) (s : S) (t : T) := x s t - mean (x s)
noncomputable def numerator (x y : S → T → ℝ) (s : S) := ∑ t, dx x s t * y s t
noncomputable def variation (x : S → T → ℝ) (s : S) := ∑ t, dx x s t ^ 2

omit [MeasurableSpace S] in
theorem centered (x : S → T → ℝ) (s : S) : ∑ t, dx x s t = 0 := by
  have hn : (Fintype.card T : ℝ) ≠ 0 := by positivity
  simp [dx,mean,sum_sub_distrib,mul_div_cancel₀ _ hn]

omit [MeasurableSpace S] in
/-- The invariant term a includes observed and unobserved variables.
    There is no orthogonality condition between a and the regressors. -/
theorem decomposition (x y e : S → T → ℝ) (a : S → ℝ) (b : ℝ)
    (model : ∀ s t, y s t = a s + b*x s t + e s t) (s : S) :
    numerator x y s = variation x s * b + ∑ t, dx x s t * e s t := by
  have term (t : T) : dx x s t * y s t = dx x s t ^ 2 * b + dx x s t * e s t +
      dx x s t * (a s + b*mean (x s)) := by rw [model]; unfold dx; ring
  simp only [numerator,term,sum_add_distrib,← sum_mul,centered,zero_mul,add_zero,variation]

/-- A strong law over independent units. Strict exogeneity implies
    these date moments by testing against the centered regressor.
    They allow arbitrary within-unit heteroskedasticity. -/
theorem within (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (x y e : S → T → ℝ) (a : S → ℝ) (b : ℝ)
    (model : ∀ s t, y s t = a s + b*x s t + e s t)
    (mu : Measurable (numerator x y)) (md : Measurable (variation x))
    (idn : Integrable (variation x ∘ X 0) P)
    (pos : 0 < ∫ ω, variation x (X 0 ω) ∂P)
    (ie : ∀ t, Integrable (fun ω => dx x (X 0 ω) t * e (X 0 ω) t) P)
    (orth : ∀ t, (∫ ω, dx x (X 0 ω) t * e (X 0 ω) t ∂P) = 0) :
    ∀ᵐ ω ∂P, (∀ᶠ n in atTop, 0 < Ratio.avg X (variation x) n ω) ∧
      Tendsto (fun n => Ratio.fit X (numerator x y) (variation x) n ω) atTop (𝓝 b) := by
  have eq := decomposition x y e a b model
  have hs : Integrable (fun ω => ∑ t, dx x (X 0 ω) t * e (X 0 ω) t) P :=
    integrable_finsetSum _ (fun t _ => ie t)
  have iu : Integrable (numerator x y ∘ X 0) P := by
    simp only [Function.comp_def,eq]
    exact (idn.mul_const b).add hs
  refine Ratio.consistent ind ident mu md iu idn pos rfl ?_
  simp only [eq]
  unfold Function.comp at idn
  rw [integral_add (idn.mul_const b) hs,integral_mul_const,
    integral_finsetSum _ (fun t _ => ie t)]
  simp [orth]

omit [MeasurableSpace S] [MeasurableSpace Ω] in
/-- Within slope if e has a component correlated with deviations.
    A time-invariant effect is absorbed, a time-varying shock need
    not be. This construction holds for every nonconstant sample. -/
theorem endogenous (x y : S → T → ℝ) (a : S → ℝ) (b d : ℝ)
    (model : ∀ s t, y s t = a s + b*x s t + d*dx x s t) (n : ℕ) (ω : Ω)
    (rank : Ratio.avg X (variation x) n ω ≠ 0) :
    Ratio.fit X (numerator x y) (variation x) n ω = b+d := by
  have h (s : S) : numerator x y s = variation x s * (b+d) := by
    rw [decomposition x y (fun s t => d*dx x s t) a b model, mul_add]
    congr 1
    rw [variation,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [Ratio.fit,div_eq_iff rank]
  simp only [Ratio.avg,h,← sum_mul]
  ring

/-- A unit-level weighted regression with an intercept. Use
    w = T*(1-theta)^2, x = unit mean regressor, y = unit mean outcome. -/
noncomputable def between (X : ℕ → Ω → S) (w x y : S → ℝ) (n : ℕ) (ω : Ω) :=
  let m := fun f => Ratio.avg X f n ω
  (m (w*x*y)*m w - m (w*x)*m (w*y)) /
    (m (w*x*x)*m w - m (w*x)*m (w*x))

/-- The weighted mean restriction is for the composite unit error.
    With c a contextual effect, the limit is b+c rather than b. -/
theorem betweenLimit (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (w x y : S → ℝ) (a b c : ℝ)
    (mw : Measurable w) (mx : Measurable x) (my : Measurable y)
    (iw : Integrable (w ∘ X 0) P) (ix : Integrable ((w*x) ∘ X 0) P)
    (iy : Integrable ((w*y) ∘ X 0) P) (ixx : Integrable ((w*x*x) ∘ X 0) P)
    (ixy : Integrable ((w*x*y) ∘ X 0) P)
    (rank : (∫ ω, (w*x*x) (X 0 ω) ∂P)*(∫ ω, w (X 0 ω) ∂P) >
      (∫ ω, (w*x) (X 0 ω) ∂P)*(∫ ω, (w*x) (X 0 ω) ∂P))
    (h0 : (∫ ω, (w*y) (X 0 ω) ∂P) = a*(∫ ω, w (X 0 ω) ∂P) +
      (b+c)*(∫ ω, (w*x) (X 0 ω) ∂P))
    (h1 : (∫ ω, (w*x*y) (X 0 ω) ∂P) = a*(∫ ω, (w*x) (X 0 ω) ∂P) +
      (b+c)*(∫ ω, (w*x*x) (X 0 ω) ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => between X w x y n ω) atTop (𝓝 (b+c)) := by
  filter_upwards [Ratio.average ind ident mw iw,Ratio.average ind ident (mw.mul mx) ix,
    Ratio.average ind ident (mw.mul my) iy,Ratio.average ind ident ((mw.mul mx).mul mx) ixx,
    Ratio.average ind ident ((mw.mul mx).mul my) ixy] with ω hw hx hy hxx hxy
  have h := ((hxy.mul hw).sub (hx.mul hy)).div ((hxx.mul hw).sub (hx.mul hx))
    (sub_pos.mpr rank).ne'
  convert! h using 2
  symm
  rw [div_eq_iff (sub_pos.mpr rank).ne',h1,h0]
  ring

variable [IsProbabilityMeasure P]

/-- Scalar test with estimated normalizations. For the unrestricted
    estimates b,c take Z = sqrt(n)*(c-b). The restricted difference
    is t*(c-b) for t = v/(u+v). V and W are n times the variance
    estimates for c-b and the restricted difference, respectively.
    The two Wald statistics then differ by a term with point mass
    limit zero. This does not assume independence of the estimators. -/
theorem comparison {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q]
    {Z V W t : ℕ → Ω → ℝ} {Y : A → ℝ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (clt : TendstoInDistribution Z atTop Y (fun _ => P) Q)
    (mV : ∀ n, AEMeasurable (V n) P) (mW : ∀ n, AEMeasurable (W n) P)
    (mt : ∀ n, AEMeasurable (t n) P)
    (cv : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (1/u+1/v)))
    (cw : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 (1/u-1/(u+v))))
    (ct : ∀ᵐ ω ∂P, Tendsto (fun n => t n ω) atTop (𝓝 (v/(u+v)))) :
    TendstoInDistribution (fun n ω => (t n ω * Z n ω)^2 / W n ω - (Z n ω)^2 / V n ω)
      atTop (fun _ : A => (0:ℝ)) (fun _ => P) Q := by
  let L := fun n ω => (t n ω)^2 / W n ω - 1 / V n ω
  have ml : ∀ n, AEMeasurable (L n) P := fun n =>
    (((mt n).pow_const 2).div (mW n)).sub (aemeasurable_const.div (mV n))
  have sl : TendstoInMeasure P L atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae fun n => (ml n).aestronglyMeasurable
    filter_upwards [cv,cw,ct] with ω hV hW ht
    have e : 1/u-1/(u+v) = v/(u*(u+v)) := by field_simp; ring
    rw [e] at hW
    have h := ((ht.pow 2).div hW (by positivity)).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div hV (by positivity))
    have eq : (v/(u+v))^2/(v/(u*(u+v))) - 1/(1/u+1/v) = 0 := by
      rw [show 1/u+1/v = (u+v)/(u*v) by field_simp; ring]
      field_simp
      ring
    rw [eq] at h
    exact h
  have h := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => z.1^2 * z.2) (by fun_prop) sl ml
  simp only [mul_zero] at h
  have e (n : ℕ) (ω : Ω) :
      (t n ω*Z n ω)^2/W n ω - (Z n ω)^2/V n ω = (Z n ω)^2 * L n ω := by
    unfold L
    ring
  simp_rw [e]
  exact h

end TopicsSampling.Panel
