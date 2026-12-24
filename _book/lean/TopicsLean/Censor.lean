import TopicsLean.TerzaBase
import TopicsLean.Probit

namespace TopicsLean.Censor
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
open CausalEconometrics.PoissonIV TopicsLean.Probit

/-- Chapter 29. Conditional on Z take latent treatment m+sX where X
    has the standard normal law. Express the censored event in X. -/
theorem event (x m s : ℝ) (hs : 0 < s) :
    max (m+s*x) 0 = 0 ↔ x ≤ -m/s := by
  rw [le_div_iff₀ hs,max_eq_right_iff]
  constructor <;> intro h <;> linarith

theorem truncated (m s : ℝ) (hs : 0 < s) :
    let u := -m/s
    let φ := gaussianPDFReal 0 1
    (∫ x in Iic u, (m+s*x)*φ x) / Φ u = m-s*(φ u/Φ u) ∧
    m-s*(φ u/Φ u) < 0 := by
  intro u φ
  have prob : 0 < Φ u := (standardNormalScore u).2.2
  have gap : IntegrableOn (fun x => (u-x)*φ x) (Iic u) :=
    (standardNormalMoments u 0).1.integrableOn
  have tail : Tendsto Φ atBot (𝓝 0) := by
    convert tendsto_cdf_atBot (gaussianReal 0 1) using 1
    funext t
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (standardNormalScore t).2.2.le]
    rfl
  have decay : Tendsto φ atBot (𝓝 0) := by
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
      (by norm_num : (0:ℝ) < 1/2) (0:ℝ)).mono_left atBot_le_cocompact
    simp only [Real.rpow_zero,one_mul] at h
    convert h.const_mul (Real.sqrt (2*Real.pi))⁻¹ using 1
    · funext t
      simp only [φ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [show -(t^2)/2 = -(1/2:ℝ)*t^2 by ring]
    · ring
  have lim : Tendsto (fun x => u*Φ x+φ x) atBot (𝓝 0) := by
    simpa using (tail.const_mul u).add decay
  have prim (x : ℝ) : HasDerivAt (fun t => u*Φ t+φ t) ((u-x)*φ x) x := by
    convert ((cdfDerivative x).const_mul u).add (standardNormalScore x).1 using 1
    unfold φ
    ring
  have eq := integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => prim x) gap lim
  simp only [sub_zero] at eq
  have pos := (truncatedPositive φ u 0 (fun x => (standardNormalScore x).2.1)
    gap (standardNormalMoments u 0).2.integrableOn).1
  rw [eq] at pos
  have su : s*u = -m := by unfold u; field_simp;ring
  constructor
  · have rewrite : (fun x => (m+s*x)*φ x) = (fun x => -s*((u-x)*φ x)) := by
      funext x
      rw [← mul_assoc,neg_mul, mul_sub,su]
      ring
    rw [rewrite,integral_const_mul,eq]
    rw [neg_mul,mul_add,← mul_assoc,su]
    field_simp
    ring
  · rw [← mul_div_assoc,sub_neg,lt_div_iff₀ prob]
    nlinarith only [mul_pos hs pos,congrArg (fun v => v*Φ u) su]

/-- Within a stratum of observed T,Z, suppose latent R = z + k η,
    outcome βT+g+dη+ε. Here z,g contain all intercepts. -/
theorem conditional {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (η ε : Ω → ℝ)
    (t z k g β d r : ℝ) (hk : k ≠ 0)
    (hi : Integrable η P) (he : Integrable ε P)
    (latent : ∫ i, z+k*η i ∂P = r) (zero : ∫ i, ε i ∂P = 0) :
    (∫ i, β*t+g+d*η i+ε i ∂P) = β*t+(g-z*(d/k))+(d/k)*r := by
  have h : ∀ a b : ℝ, (∫ i, a+b*η i ∂P) = a+b*∫ i, η i ∂P := by
    intro a b
    rw [integral_add (integrable_const a) (hi.const_mul b),integral_const_mul]
    simp
  rw [h] at latent
  have io : Integrable (fun i => β*t+g+d*η i) P := (integrable_const _).add (hi.const_mul _)
  rw [integral_add io he,h,zero,← latent]
  field_simp
  ring

theorem revealed (r t : ℝ) (obs : t = max r 0) (hp : 0 < t) : r = t := by
  rcases le_total 0 r with h|h
  · exact (obs.trans (max_eq_left h)).symm
  · rw [obs,max_eq_right h] at hp
    exact (lt_irrefl _ hp).elim

/-- Positive rows alone identify only a sum. An atom and positive
    support in the same stratum can separate it. -/
theorem rank (t u r b c d : ℝ) (ht : t ≠ u) (hr : r ≠ 0)
    (first : b*t+c+d*t=0) (second : b*u+c+d*u=0) (atom : c+d*r=0) :
    b=0 ∧ c=0 ∧ d=0 := by
  have h : (b+d)*(t-u)=0 := by linear_combination first - second
  have hd := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ht)
  have hc : c=0 := by linear_combination first - t*hd
  have hz := (mul_eq_zero.mp (show d*r=0 by linarith)).resolve_right hr
  exact ⟨by linarith,hc,hz⟩

/-- Symmetry without a specified center. With equal branch probabilities,
    pair a uniform positive R in [1,2] with its reflection around 0 or
    around -3/4. Both observed samples coincide. -/
theorem symmetricPair (r : ℝ) (hr : 1 ≤ r) :
    let l := -r
    let k := -1.5-r
    (r+l)/2=0 ∧ (r+k)/2= -0.75 ∧
    max l 0 = 0 ∧ max k 0 = 0 ∧ max r 0 = r ∧
    1*r+1*r = 1.5*r+0.5*r ∧
    1*l+(r-1.5) = -1.5 ∧ 0.5*k+0.5*(r-1.5) = -1.5 := by
  dsimp
  rw [max_eq_right (show -r ≤ 0 by linarith),
      max_eq_right (show -1.5-r ≤ 0 by linarith),max_eq_left (show 0 ≤ r by linarith)]
  norm_num; constructor <;> ring_nf
  trivial

theorem atomMean :
    (∫ r in (1:ℝ)..2, (r-1.5)) = 0 ∧
    (∫ r in (1:ℝ)..2, -r) = -1.5 ∧
    (∫ r in (1:ℝ)..2, -1.5-r) = -3 := by
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
      intervalIntegral.integral_neg,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
      integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const]
  norm_num

end TopicsLean.Censor
