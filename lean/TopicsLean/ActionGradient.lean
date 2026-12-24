import TopicsLean.TiltPath

namespace TopicsLean.Rule
open Finset MeasureTheory TopicsLean.Tilt

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]

/-- Subprobability measures give the joint law by covariate cell.
    w selects an action within each cell. Divide its weighted first
    moment by its mass, and include changes in the covariate law. -/
noncomputable def arm (μ : I → Measure Ω) (S w Y : I → Ω → ℝ) (t : ℝ) :=
  ∑ i, moment (μ i) (S i) (fun _ => 1) t *
    (moment (μ i) (S i) (fun z => w i z*Y i z) t / moment (μ i) (S i) (w i) t)

noncomputable def reward (μ : Measure Ω) (w Y : Ω → ℝ) (z : Ω) :=
  let q := ∫ _ : Ω, (1:ℝ) ∂μ
  let d := ∫ x, w x ∂μ
  let m := (∫ x, w x*Y x ∂μ)/d
  q/d*w z*(Y z-m)+m

theorem actionPath (μ : I → Measure Ω) [∀ i, IsFiniteMeasure (μ i)]
    (S w Y : I → Ω → ℝ) (ψ : ℝ)
    (hs : ∀ i, Integrable (S i) (μ i)) (hw : ∀ i, Integrable (w i) (μ i))
    (hy : ∀ i, Integrable (fun z => w i z*Y i z) (μ i))
    (hws : ∀ i, Integrable (fun z => w i z*S i z) (μ i))
    (hys : ∀ i, Integrable (fun z => w i z*Y i z*S i z) (μ i))
    (hd : ∀ i, 0 < ∫ z, w i z ∂μ i)
    (center : ∑ i, ∫ z, S i z ∂μ i = 0) :
    HasDerivAt (arm μ S w Y)
      (∑ i, ∫ z, (reward (μ i) (w i) (Y i) z-ψ)*S i z ∂μ i) 0 := by
  simpa only [arm,reward,origin] using influence μ S w Y ψ hs hw hy hws hys hd center

/-- Subtract the two action paths. Their difference has gradient equal
    to the reward contrast centered by the difference in target means. -/
theorem effectPath (μ : I → Measure Ω) (S a b : I → Ω → ℝ)
    (A B : ℝ → ℝ) (u v : ℝ)
    (da : HasDerivAt A (∑ i, ∫ z, (a i z-u)*S i z ∂μ i) 0)
    (db : HasDerivAt B (∑ i, ∫ z, (b i z-v)*S i z ∂μ i) 0)
    (ia : ∀ i, Integrable (fun z => (a i z-u)*S i z) (μ i))
    (ib : ∀ i, Integrable (fun z => (b i z-v)*S i z) (μ i)) :
    HasDerivAt (fun t => A t-B t)
      (∑ i, ∫ z, (a i z-b i z-(u-v))*S i z ∂μ i) 0 := by
  convert da.sub db using 1
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← integral_sub (ia i) (ib i)]
  apply integral_congr_ae
  filter_upwards with z
  ring

theorem residual (μ : Measure Ω) (w Y : Ω → ℝ)
    (hw : Integrable w μ) (hy : Integrable (fun z => w z*Y z) μ)
    (hd : 0 < ∫ z, w z ∂μ) :
    (∫ z, w z*(Y z-(∫ x, w x*Y x ∂μ)/(∫ x, w x ∂μ)) ∂μ) = 0 := by
  simp_rw [mul_sub]
  rw [integral_sub hy (hw.mul_const _),integral_mul_const]
  field_simp

/-- On a finite support of positive masses, testing all mean-zero
    directions determines a unique centered gradient. -/
theorem canonical (p a b : I → ℝ) (hp : ∀ i, 0 < p i)
    (ha : ∑ i, p i*a i = 0) (hb : ∑ i, p i*b i = 0)
    (test : ∀ s : I → ℝ, ∑ i, p i*s i = 0 →
       ∑ i, p i*a i*s i = ∑ i, p i*b i*s i) :
    a = b := by
  have h := test (fun i => a i-b i) (by simp only [mul_sub,sum_sub_distrib,ha,hb,sub_self])
  have zero : ∑ i, p i*(a i-b i)^2 = 0 := by
    rw [← sub_eq_zero,← sum_sub_distrib] at h
    exact Eq.trans (sum_congr rfl (fun i _ => by ring)) h
  funext i
  have d := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hp i).le (sq_nonneg (a i-b i)))).mp zero i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp d).resolve_left (hp i).ne'))

end TopicsLean.Rule
