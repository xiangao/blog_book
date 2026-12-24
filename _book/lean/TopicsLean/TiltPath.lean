import TopicsLean.OneStep
import TopicsLean.Tilt

namespace TopicsLean.Tilt
open MeasureTheory Finset Real

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]

/-- Chapter 36. Subprobability law of one stratum, path multiplier
    1+tS. For bounded scores this is nonnegative near the origin. -/
noncomputable def moment (μ : Measure Ω) (S f : Ω → ℝ) (t : ℝ) :=
  ∫ z, f z * (1 + t*S z) ∂μ

@[simp]
theorem origin (μ : Measure Ω) (S f : Ω → ℝ) :
    moment μ S f 0 = ∫ z, f z ∂μ := by simp [moment]

theorem slope (μ : Measure Ω) (S f : Ω → ℝ) (hf : Integrable f μ)
    (h : Integrable (fun z => f z * S z) μ) :
    HasDerivAt (moment μ S f) (∫ z, f z * S z ∂μ) 0 := by
  have eq (t : ℝ) : moment μ S f t = (∫ z, f z ∂μ) + t*(∫ z, f z*S z ∂μ) := by
    unfold moment
    rw [← integral_const_mul,← integral_add hf (h.const_mul t)]
    apply integral_congr_ae
    filter_upwards with z
    ring
  simp_rw [funext eq]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (∫ z, f z*S z ∂μ)).const_add
    (∫ z, f z ∂μ))

/-- The stratum contribution to the score pairing. D is the weighted
    mass, q the ordinary mass. Thus D/q is the conditional normalizer. -/
theorem pairing (μ : Measure Ω) (S w Y : Ω → ℝ) (q D m ψ : ℝ)
    (hs : Integrable S μ) (hw : Integrable (fun z => w z*S z) μ)
    (hy : Integrable (fun z => w z*Y z*S z) μ) :
    (∫ z, S z ∂μ)*(m-ψ) + q/D*((∫ z, w z*Y z*S z ∂μ) - (∫ z, w z*S z ∂μ)*m) =
    ∫ z, (q/D*w z*(Y z-m)+m-ψ)*S z ∂μ := by
  rw [← integral_mul_const,← integral_mul_const,← integral_sub hy (hw.mul_const m),
    ← integral_const_mul]
  have hi : Integrable (fun z => q/D*(w z*Y z*S z-w z*S z*m)) μ :=
    (hy.sub (hw.mul_const m)).const_mul (q/D)
  rw [← integral_add (hs.mul_const (m-ψ)) hi]
  apply integral_congr_ae
  filter_upwards with z
  ring

/-- Equation 3 on a finite baseline partition. Within a cell the joint
    dose and response may have any law, including atoms. Take w=exp(δ A)
    for a fixed tilt. Cells may also include the side of a reflected tilt.
    Both the ordinary masses and weighted ratios vary along the path. -/
theorem influence (μ : I → Measure Ω) [∀ i, IsFiniteMeasure (μ i)]
    (S w Y : I → Ω → ℝ) (ψ : ℝ)
    (hs : ∀ i, Integrable (S i) (μ i)) (hw : ∀ i, Integrable (w i) (μ i))
    (hy : ∀ i, Integrable (fun z => w i z*Y i z) (μ i))
    (hws : ∀ i, Integrable (fun z => w i z*S i z) (μ i))
    (hys : ∀ i, Integrable (fun z => w i z*Y i z*S i z) (μ i))
    (hd : ∀ i, 0 < ∫ z, w i z ∂μ i)
    (center : ∑ i, ∫ z, S i z ∂μ i = 0) :
    let q := fun i => moment (μ i) (S i) (fun _ => 1)
    let D := fun i => moment (μ i) (S i) (w i)
    let N := fun i => moment (μ i) (S i) (fun z => w i z*Y i z)
    let m := fun i => N i 0 / D i 0
    HasDerivAt (fun t => ∑ i, q i t*(N i t/D i t))
      (∑ i, ∫ z, (q i 0/D i 0*w i z*(Y i z-m i)+m i-ψ)*S i z ∂μ i) 0 := by
  intro q D N m
  have dq (i : I) : HasDerivAt (q i) (∫ z, S i z ∂μ i) 0 := by
    simpa only [one_mul] using slope (μ i) (S i) (fun _ => 1) (integrable_const _)
      (by simpa using hs i)
  have e (i : I) := pairing (μ i) (S i) (w i) (Y i) (q i 0) (D i 0) (m i) ψ
    (hs i) (hws i) (hys i)
  simp_rw [← e]
  exact OneStep.path q D N _ _ _ ψ dq
    (fun i => slope _ _ _ (hw i) (hws i))
    (fun i => slope _ _ _ (hy i) (hys i)) (by simpa [D] using hd) center

/-- The centering constant is the policy mean for a unit total mass. -/
theorem centerMean (q m : I → ℝ) (h : ∑ i, q i = 1) :
    ∑ i, q i * (m i - ∑ j, q j*m j) = 0 := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h,one_mul,sub_self]

theorem drift (n b m a : ℝ) (hb : b ≠ 0) :
    n*(m-a)/b+a-m = (b-n)/b*(a-m) := by field_simp; ring

theorem numeratorOnly :
    let η : ℝ := 1
    let ν : ℝ := 1
    let b : ℝ := 2
    (η-ν*(η/b))/b+η/b-η/ν = -1/4 := by norm_num

/-- Differentiate a finite normalizer and the weighted first moment. -/
noncomputable def weight (p a : I → ℝ) (δ : ℝ) (i : I) := p i * exp (δ*a i)

omit [Fintype I] in
theorem weightSlope (p a : I → ℝ) (δ : ℝ) (i : I) :
    HasDerivAt (fun t => weight p a t i) (weight p a δ i * a i) δ := by
  simpa [weight,mul_assoc] using
    (((hasDerivAt_id' δ).mul_const (a i)).exp.const_mul (p i))

theorem variance (p a : I → ℝ) (δ : ℝ) (pos : 0 < ∑ i, weight p a δ i) :
    let D := fun t => ∑ i, weight p a t i
    let N := fun t => ∑ i, weight p a t i * a i
    HasDerivAt (fun t => N t / D t)
      ((∑ i, weight p a δ i * (a i - N δ/D δ)^2) / D δ) δ := by
  intro D N
  have dD : HasDerivAt D (N δ) δ := HasDerivAt.sum (fun i _ => weightSlope p a δ i)
  have dN : HasDerivAt N (∑ i, weight p a δ i * a i * a i) δ :=
    HasDerivAt.sum (fun i _ => (weightSlope p a δ i).mul_const (a i))
  have h : D δ ≠ 0 := pos.ne'
  have id (i : I) : weight p a δ i * (a i - N δ/D δ)^2 =
      weight p a δ i*a i*a i - weight p a δ i*a i*(2*N δ/D δ) +
      weight p a δ i*(N δ/D δ)^2 := by ring
  convert dN.div dD h using 1
  simp_rw [id,sum_add_distrib,sum_sub_distrib,← sum_mul]
  change ((_ - N δ * _) + D δ * _) / D δ = _
  field_simp
  ring

theorem ratioSlope (p a : I → ℝ) (δ x : ℝ) (pos : 0 < ∑ i, weight p a δ i) :
    let D := fun t => ∑ i, weight p a t i
    let N := ∑ i, weight p a δ i * a i
    HasDerivAt (fun t => exp (t*x)/D t)
      (exp (δ*x)/D δ * (x - N/D δ)) δ := by
  intro D N
  have dD : HasDerivAt D N δ := HasDerivAt.sum (fun i _ => weightSlope p a δ i)
  have h : D δ ≠ 0 := pos.ne'
  convert ((hasDerivAt_id' δ).mul_const x).exp.div dD h using 1
  field_simp
  ring

/-- For a binary dose the tilt multiplies the odds. -/
theorem odds (p δ : ℝ) (hp : 0 < p) (hu : p < 1) :
    let r := exp δ*p/(1-p+exp δ*p)
    r/(1-r) = exp δ*(p/(1-p)) := by
  intro r
  have h : 0 < 1-p+exp δ*p := add_pos (by linarith) (by positivity)
  have eq : 1-r = (1-p)/(1-p+exp δ*p) := by
    unfold r; field_simp
  rw [eq]
  unfold r
  field_simp

/-- A reflected tilt at 1/2 with support {0,1} cannot reach the
    target even for the Lipschitz response |a-1/2|. Each side contains
    one atom so neither conditional distribution changes at any tilt. -/
theorem gap (p δ : ℝ) (hp : 0 < p) (hu : p < 1) :
    p * (exp (δ*0)*p*|0-(1:ℝ)/2|/(exp (δ*0)*p)) +
    (1-p) * (exp (-δ*1)*(1-p)*|1-(1:ℝ)/2|/(exp (-δ*1)*(1-p))) -
    |(1:ℝ)/2-1/2| = 1/2 := by
  have hn : 0 < 1-p := by linarith
  rw [mul_div_cancel_left₀ _ (show exp (δ*0)*p ≠ 0 by positivity),
      mul_div_cancel_left₀ _ (show exp (-δ*1)*(1-p) ≠ 0 by positivity)]
  norm_num [abs_div]
  ring

end TopicsLean.Tilt
