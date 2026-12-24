import TopicsLean.ArmLaw

namespace TopicsLean.ArmMixture
open Finset StratumLaw ArmLaw

variable {S : Type*} [Fintype S] {V : Submodule ℝ (S → ℝ)}
    {q p f u v a : S → ℝ} {τ ρ : ℝ}

noncomputable def weight (q p f : S → ℝ) (ρ : ℝ) :=
  (1-ρ) * spread (controls q p ρ) f / within q p f ρ

noncomputable def lossLine (r f y : S → ℝ) (b : ℝ) :=
  ∑ i, r i * (y i - avg r y - b * (f i - avg r f))^2

/-- Profiling the intercept leaves the centered loss. -/
theorem profile (r f y : S → ℝ) (mass : ∑ i, r i = 1) (a b : ℝ) :
    (∑ i, r i * (y i - a - b * f i)^2) =
      lossLine r f y b + (avg r y - a - b * avg r f)^2 := by
  let c := avg r y - a - b * avg r f
  have z : ∑ i, r i * (y i - avg r y - b * (f i - avg r f)) = 0 := by
    simp only [mul_sub,mul_left_comm (r _) b,sum_sub_distrib,← mul_sum,← sum_mul,mass]
    unfold avg
    ring
  have e (i : S) : r i * (y i - a - b * f i)^2 =
      r i * (y i - avg r y - b * (f i - avg r f))^2 +
      2*c*(r i * (y i - avg r y - b * (f i - avg r f))) + c^2*r i := by
    unfold c
    ring
  simp only [e,sum_add_distrib,← mul_sum,z,mass,mul_zero,add_zero,mul_one]
  rfl

def Line (r f y : S → ℝ) (b : ℝ) :=
  ∑ i, r i*(f i-avg r f)*(y i-avg r y-b*(f i-avg r f)) = 0

theorem lineFit (r f y : S → ℝ) (hr : ∀ i, 0 ≤ r i) (b : ℝ) :
    (∀ z, lossLine r f y b ≤ lossLine r f y z) ↔ Line r f y b := by
  let g := ∑ i, r i*(f i-avg r f)*(y i-avg r y-b*(f i-avg r f))
  have step (z : ℝ) :
      lossLine r f y (b+z) = lossLine r f y b + spread r f * (z*z) + (-2*g)*z := by
    simp only [lossLine,spread,g,sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  constructor
  · intro h
    have poly (z : ℝ) : 0 ≤ spread r f * (z*z) + (-2*g)*z + 0 := by
      linarith only [h (b+z),step z]
    have d := discrim_le_zero poly
    simp only [discrim,mul_zero,sub_zero] at d
    change g = 0
    nlinarith [sq_nonneg g]
  · intro h z
    change g = 0 at h
    have nn : 0 ≤ spread r f := sum_nonneg fun i _ => mul_nonneg (hr i) (sq_nonneg _)
    have e := step (z-b)
    rw [add_sub_cancel,h] at e
    nlinarith [mul_nonneg nn (sq_nonneg (z-b))]

theorem affine (r f y : S → ℝ) (mass : ∑ i, r i = 1) (a b : ℝ)
    (eq : ∀ i, y i = a + b * f i) :
    ∀ i, y i = avg r y + b * (f i - avg r f) := by
  have m : avg r y = a + b * avg r f := by
    simp only [avg,eq,mul_add,mul_left_comm (r _) b,sum_add_distrib,← sum_mul,
      ← mul_sum,mass,one_mul]
  intro i
  rw [eq,m]
  ring

variable (h : Law V q p f ρ)
include h

theorem numerator (u v : S → ℝ) :
    (∑ i, q i*cross (p i) (f i) (u i) (v i)) =
      ρ*(∑ i, treated q p ρ i * (1-f i) * v i) +
      (1-ρ)*(∑ i, controls q p ρ i * (0-f i) * u i) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← mul_assoc,← mul_assoc (1-ρ),← mul_assoc (1-ρ),
      (arms h i).1,(arms h i).2,(residualized ..).2]
  ring

theorem decompose (fit : fits V q p u v a τ) (b c : ℝ)
    (ht : Line (treated q p ρ) f v b) (hc : Line (controls q p ρ) f u c)
    (den : 0 < within q p f ρ) :
    let t := treated q p ρ
    let z := controls q p ρ
    let w := weight q p f ρ
    τ = w*(avg t v - (avg z u + c*(avg t f - avg z f))) +
      (1-w)*(avg t v + b*(avg z f - avg t f) - avg z u) := by
  intro t z w
  have intercept : ρ*(1-avg t f) = (1-ρ)*avg z f := by
    have hm := total h f
    rw [(moments h).1] at hm
    dsimp [t,z]
    linarith
  have denEq : ρ * spread t f + (1-ρ)*spread z f = ρ*(1-avg t f)*(avg t f-avg z f) := by
    rw [← (moments h).2.2]
    exact geometry h
  have score := (eq_div_iff ((nondegenerate h).mp den).1.ne').mp
    (formula h.proj fit ((nondegenerate h).mp den).1)
  rw [numerator h,Projection.armMoment t f v 1 _ _ _ b (masses h).1 rfl rfl rfl ht,
    Projection.armMoment z f u 0 _ _ _ c (masses h).2 rfl rfl rfl hc,zero_sub] at score
  apply Projection.mixture ρ (avg t f) (avg z f) (avg t v) (avg z u)
    (spread t f) (spread z f) b c τ intercept _ _ den.ne'
  · linear_combination -denEq + (avg z f)*intercept
  · rw [← (moments h).2.2]
    exact score.symm

theorem convex (den : 0 < within q p f ρ) : weight q p f ρ ∈ Set.Icc (0:ℝ) 1 := by
  apply Projection.convex ρ _ _ h.lo.le h.hi.le _ _ den
  · exact sum_nonneg fun i _ => mul_nonneg (div_nonneg
      (mul_nonneg (h.nonneg i) (h.prob i).1) h.lo.le) (sq_nonneg _)
  · exact sum_nonneg fun i _ => mul_nonneg (div_nonneg
      (mul_nonneg (h.nonneg i) (sub_nonneg.mpr (h.prob i).2))
      (sub_pos.mpr h.hi).le) (sq_nonneg _)

/-- Under conditional mean exchangeability, u and v are potential
    means. They must be affine in the *linear projection* f on the
    entire target support. f need not itself be a probability. -/
theorem identified (fit : fits V q p u v a τ)
    (aff : ∃ a₀ b₀ a₁ b₁ : ℝ, (∀ i, u i = a₀+b₀*f i) ∧ (∀ i, v i = a₁+b₁*f i))
    (den : 0 < within q p f ρ) :
    let att := avg (treated q p ρ) (v-u)
    let atu := avg (controls q p ρ) (v-u)
    let w := weight q p f ρ
    τ = w*att+(1-w)*atu ∧ τ-avg q (v-u) = (w-ρ)*(att-atu) ∧
    (τ = avg q (v-u) ↔ att = atu ∨
      (1-ρ)^2*spread (controls q p ρ) f = ρ^2*spread (treated q p ρ) f) := by
  intro att atu w
  obtain ⟨a₀,b₀,a₁,b₁,h₀,h₁⟩ := aff
  let t := treated q p ρ
  let c := controls q p ρ
  have ht := affine t f v (masses h).1 a₁ b₁ h₁
  have hc := affine c f u (masses h).2 a₀ b₀ h₀
  have lt : Line t f v b₁ := by
    unfold Line
    apply sum_eq_zero
    intro i _
    nth_rw 1 [ht i]
    ring
  have lc : Line c f u b₀ := by
    unfold Line
    apply sum_eq_zero
    intro i _
    nth_rw 1 [hc i]
    ring
  have eq : τ = w*att+(1-w)*atu := by
    have rt : att = avg t v - (avg c u+b₀*(avg t f-avg c f)) := by
      have s := Projection.identify t f v u (avg t f) (avg t v) (avg c u) b₁ b₀
        (avg t f) (avg c f) (masses h).1 rfl ht hc
      simp only [sub_self,mul_zero,add_zero] at s
      exact s
    have rc : atu = avg t v+b₁*(avg c f-avg t f)-avg c u := by
      have s := Projection.identify c f v u (avg c f) (avg t v) (avg c u) b₁ b₀
        (avg t f) (avg c f) (masses h).2 rfl ht hc
      simp only [sub_self,mul_zero,add_zero] at s
      exact s
    rw [rt,rc]
    exact decompose h fit b₁ b₀ lt lc den
  refine ⟨eq,?_,?_⟩
  · rw [eq,total h]
    dsimp [att,atu]
    ring
  · rw [eq,total h]
    exact mixtureEqATE ρ _ _ att atu den.ne'

end TopicsLean.ArmMixture
