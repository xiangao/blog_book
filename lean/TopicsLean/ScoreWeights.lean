import TopicsLean.ArmMixture
import TopicsLean.OutcomeWeights

namespace TopicsLean.ScoreWeights
open Finset ArmLaw ArmMixture Matrix EconometricsGuide.OLS
open scoped Matrix

variable {I K : Type*} [Fintype I] [Fintype K]

/-- Weight on observation i for a scalar regression evaluated at M.
    For a target distribution, M is its mean fitted treatment score. -/
noncomputable def factor (r f : I → ℝ) (M : ℝ) (i : I) :=
  1 + (M - avg r f) / spread r f * (f i - avg r f)

theorem evaluate (r f y : I → ℝ) (M b : ℝ) (mass : ∑ i, r i = 1)
    (h : 0 < spread r f) (fit : Line r f y b) :
    ∑ i, r i * factor r f M i * y i = avg r y + b * (M - avg r f) := by
  have s := Projection.armMoment r f y (avg r f) _ _ _ b mass rfl rfl rfl fit
  change (∑ i, r i * (avg r f-f i) * y i) =
    (avg r f-avg r f)*avg r y-b*spread r f at s
  have z (i) : r i * factor r f M i * y i =
      r i*y i - (M-avg r f)/spread r f * (r i*(avg r f-f i)*y i) := by
    unfold factor
    ring
  simp_rw [z]
  rw [sum_sub_distrib,← mul_sum,s,sub_self,zero_mul,zero_sub]
  change avg r y - _ = _
  field_simp
  ring

theorem reproduce (r f : I → ℝ) (M : ℝ) (mass : ∑ i, r i = 1)
    (h : 0 < spread r f) :
    (∑ i, r i * factor r f M i) = 1 ∧ (∑ i, r i * factor r f M i * f i) = M := by
  have k : avg r (fun _ => 1) = 1 := by simp [avg,mass]
  have a := evaluate r f (fun _ => 1) M 0 mass h (by simp [Line,k])
  have b := evaluate r f f M 1 mass h (by simp [Line])
  exact ⟨by simpa [k] using a,by simpa using b⟩

/-- If full regression weights also reproduce the scalar score,
    the difference is orthogonal to the fitted scalar weights.
    r is the within-arm base law. g is the full weighting factor. -/
theorem expansion (r f g : I → ℝ) (M : ℝ) (mass : ∑ i, r i = 1)
    (h : 0 < spread r f) (one : ∑ i, r i * g i = 1) (bal : ∑ i, r i * g i * f i = M) :
    (∑ i, r i * (g i)^2) = 1 + (M-avg r f)^2 / spread r f +
      ∑ i, r i * (g i-factor r f M i)^2 := by
  have e (u : I → ℝ) (x : ∑ i, r i*u i = 1) (y : ∑ i, r i*u i*f i = M) :
      (∑ i, r i*u i*factor r f M i) = 1 + (M-avg r f)^2 / spread r f := by
    have eq (i : I) : r i*u i*factor r f M i = r i*u i +
        (M-avg r f)/spread r f*(r i*u i*f i-avg r f*(r i*u i)) := by
      unfold factor
      ring
    simp_rw [eq]
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,x,y]
    ring
  obtain ⟨o,m⟩ := reproduce r f M mass h
  have step (i : I) : r i*(g i-factor r f M i)^2 =
      r i*(g i)^2 - 2*(r i*g i*factor r f M i) + r i*factor r f M i*factor r f M i := by ring
  simp_rw [step]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,e g one bal,e _ o m]
  ring

theorem shift (r f g y : I → ℝ) (M a b : ℝ) (mass : ∑ i, r i = 1)
    (h : 0 < spread r f) (one : ∑ i, r i * g i = 1) (bal : ∑ i, r i * g i * f i = M) :
    (∑ i, r i * g i * y i) - (∑ i, r i * factor r f M i * y i) =
      ∑ i, r i * (g i-factor r f M i) * (y i - a - b*f i) := by
  obtain ⟨o,m⟩ := reproduce r f M mass h
  have e (i : I) : r i * (g i-factor r f M i) * (y i - a - b*f i) =
      r i*g i*y i-r i*factor r f M i*y i - a*(r i*g i-r i*factor r f M i)
        - b*(r i*g i*f i-r i*factor r f M i*f i) := by ring
  simp only [e,sum_sub_distrib,← mul_sum,one,o,bal,m,sub_self,mul_zero,sub_zero]

/-- The adjoint normal equations yield full regression weights at a
    vector of target means. No explicit matrix inverse is required. -/
theorem full (X : Matrix I K ℝ) (m z b : K → ℝ) (y : I → ℝ)
    (fit : ∀ c, ssr X y b ≤ ssr X y c) (dual : Xᵀ *ᵥ (X *ᵥ z) = m) :
    let w := X *ᵥ z
    (∀ a, w ⬝ᵥ (X *ᵥ a) = m ⬝ᵥ a) ∧ w ⬝ᵥ y = m ⬝ᵥ b := by
  intro w
  have lin (a) : w ⬝ᵥ (X *ᵥ a) = m ⬝ᵥ a := by
    rw [dotProduct_mulVec,← mulVec_transpose,dual]
  refine ⟨lin,?_⟩
  have orth := OutcomeWeights.orthogonal X y b fit z
  rw [dotProduct_comm,dotProduct_sub,lin] at orth
  exact sub_eq_zero.mp orth

end TopicsLean.ScoreWeights
