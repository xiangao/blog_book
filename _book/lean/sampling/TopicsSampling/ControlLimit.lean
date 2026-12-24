module
public import TopicsSampling.Student

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
namespace TopicsSampling.Control
noncomputable section

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure T} [IsProbabilityMeasure Q]
    {A C F : ℕ → Ω → ℝ} {p b r : ℝ}

/-- Coefficients in the equivalent regression on treatment and instrument
    are b+r and -rp. F estimates the first-stage instrument coefficient p. -/
def stack (A C F : ℕ → Ω → ℝ) (b r p : ℝ) (n : ℕ) (w : Ω) :=
  (sqrt n*(A n w-(b+r)),sqrt n*(C n w+r*p),sqrt n*(F n w-p))

theorem expansion (a c f b r p s : ℝ) (hf : f ≠ 0) :
    s*(a+c/f-b) = s*(a-(b+r))+(s*(c+r*p)+r*(s*(f-p)))*f⁻¹ := by
  field_simp
  ring

/-- A joint limit of unrestricted coefficients suffices. The first
    stage enters with multiplier r/p, including all cross covariances. -/
theorem corrected (ma : ∀ n, AEMeasurable (A n) P)
    (mc : ∀ n, AEMeasurable (C n) P) (mf : ∀ n, AEMeasurable (F n) P)
    (hp : p ≠ 0) (cons : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 p))
    {Z : T → ℝ × ℝ × ℝ}
    (clt : TendstoInDistribution (stack A C F b r p) atTop Z (fun _ => P) Q) :
    TendstoInDistribution (fun (n : ℕ) w => sqrt n*(A n w + C n w / F n w - b)) atTop
      (fun t => (Z t).1+((Z t).2.1+r*(Z t).2.2)*p⁻¹) (fun _ => P) Q := by
  have mi (n) : AEMeasurable (fun w => (F n w)⁻¹) P := (mf n).inv
  have lim : TendstoInMeasure P (fun n w => (F n w)⁻¹) atTop (fun _ => p⁻¹) := by
    apply tendstoInMeasure_of_tendsto_ae (fun i => (mi i).aestronglyMeasurable)
    filter_upwards [cons] with w hw
    exact hw.inv₀ hp
  have law := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : (ℝ × ℝ × ℝ) × ℝ => x.1.1+(x.1.2.1+r*x.1.2.2)*x.2)
    (by fun_prop) lim mi
  refine Ratio.transfer law (fun n => aemeasurable_const.mul
    (((ma n).add ((mc n).div (mf n))).sub aemeasurable_const)) ?_
  filter_upwards [cons] with w hw
  filter_upwards [hw.eventually_ne hp] with n hn
  exact expansion _ _ _ _ _ _ _ hn

/-- Under the null the continuous-treatment first-stage coefficient
    requires consistency only. No joint central limit theorem with F
    is needed. Scale the residual variance by the estimated first stage. -/
theorem nullWald (mf : ∀ n, AEMeasurable (F n) P) (hp : p ≠ 0)
    (cons : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 p))
    {Z : T → ℝ} {V : ℕ → Ω → ℝ} {q : ℝ}
    (clt : TendstoInDistribution (fun (n : ℕ) w => sqrt n*C n w) atTop Z (fun _ => P) Q)
    (normal : HasLaw Z (gaussianReal 0 q.toNNReal) Q)
    (mv : ∀ n, AEMeasurable (V n) P)
    (var : ∀ᵐ w ∂P, Tendsto (fun n => V n w) atTop (𝓝 q)) (pos : 0 < q) :
    TendstoInDistribution
      (fun (n : ℕ) w => sqrt n*(-C n w / F n w)/sqrt (V n w/(F n w)^2))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have mi (n) : AEMeasurable (fun w => -(F n w)⁻¹) P := (mf n).inv.neg
  have lim : TendstoInMeasure P (fun n w => -(F n w)⁻¹) atTop (fun _ => -p⁻¹) := by
    apply tendstoInMeasure_of_tendsto_ae (fun i => (mi i).aestronglyMeasurable)
    filter_upwards [cons] with w hw
    exact (hw.inv₀ hp).neg
  have law := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.1*x.2) (by fun_prop) lim mi
  have eq (n : ℕ) (w) : sqrt n*C n w * -(F n w)⁻¹ = sqrt n*(-C n w / F n w) := by
    rw [div_eq_mul_inv]; ring
  simp only [eq] at law
  have g : HasLaw (fun t => Z t * -p⁻¹) (gaussianReal 0 (q/p^2).toNNReal) Q := by
    have hh := gaussianReal_div_const normal (-p)
    have e : NNReal.mk ((-p)^2) (sq_nonneg _) = (p^2).toNNReal := by
      ext
      simp [Real.toNNReal_of_nonneg (sq_nonneg p)]
    simpa only [e,zero_mul,div_eq_mul_inv,inv_neg,Real.toNNReal_mul pos.le,
      Real.toNNReal_inv] using hh
  exact Ratio.student law g (fun n => (mv n).div ((mf n).pow_const 2))
    ((var.and cons).mono fun w h => h.1.div (h.2.pow 2) (by positivity)) (by positivity)

end
end TopicsSampling.Control
