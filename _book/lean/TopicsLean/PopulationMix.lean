import TopicsLean.Projection

open MeasureTheory
namespace TopicsLean.PopulationMix

variable {Ω : Type*} {H : MeasurableSpace Ω} [M : MeasurableSpace Ω]

noncomputable def mean (P : Measure Ω) (f : Ω → ℝ) := ∫ i, f i ∂P
noncomputable def spread (P : Measure Ω) (f : Ω → ℝ) :=
  ∫ i, (f i - mean P f)^2 ∂P
noncomputable def moment (P : Measure Ω) (g : ℝ) (f y : Ω → ℝ) :=
  ∫ i, (g-f i)*y i ∂P

variable {P : Measure Ω} [IsProbabilityMeasure P] {f y : Ω → ℝ}

theorem variance (hf : Integrable f P) (hs : Integrable (f*f) P) :
    spread P f = mean P (f*f) - mean P f ^ 2 := by
  have eq (i : Ω) : (f i - mean P f)^2 =
      (f*f) i - 2*mean P f * f i + mean P f ^ 2 := by simp only [Pi.mul_apply]; ring
  unfold spread
  simp_rw [eq]
  have hx : Integrable (fun i => (f*f) i - 2*mean P f * f i) P :=
    hs.sub (hf.const_mul (2*mean P f))
  rw [integral_add hx (integrable_const _),
    integral_sub hs (hf.const_mul _),integral_const_mul,integral_const]
  simp [mean]
  ring

theorem projected (hf : Integrable f P) (hs : Integrable (f*f) P) (g : ℝ) :
    moment P g f f = (g-mean P f)*mean P f-spread P f := by
  rw [variance hf hs]
  conv_lhs => simp only [moment,sub_mul]
  change (∫ i, g*f i - (f*f) i ∂P) = _
  rw [integral_sub (hf.const_mul _) hs,integral_const_mul]
  simp only [mean,Pi.mul_apply]
  ring

/-- Under an arm law P, the same conditional mean restriction supplies
    both the outcome mean and its treatment-residual moment. -/
theorem linear (le : H ≤ M) (mf : StronglyMeasurable[H] f)
    (hf : Integrable f P) (hs : Integrable (f*f) P)
    (hy : Integrable y P) (prod : Integrable (f*y) P) (a b g : ℝ)
    (reg : P[y|H] =ᵐ[P] fun i => a+b*f i) :
    mean P y = a+b*mean P f ∧
    moment P g f y = (g-mean P f)*mean P y-b*spread P f := by
  have m : mean P y = a+b*mean P f := by
    unfold mean
    rw [← integral_condExp (f := y) le,integral_congr_ae reg,
      integral_add (integrable_const _) (hf.const_mul b),integral_const_mul]
    simp
  have pair : mean P (f*y) = a*mean P f + b*mean P (f*f) := by
    have h := (condExp_mul_of_stronglyMeasurable_left mf prod hy).trans
      (Filter.EventuallyEq.rfl.mul reg)
    have eq (i) : f i*(a+b*f i) = a*f i+b*(f*f) i := by simp;ring
    unfold mean
    rw [← integral_condExp (f := f*y) le,integral_congr_ae h]
    simp only [Pi.mul_apply]
    simp_rw [eq]
    rw [integral_add (hf.const_mul _) (hs.const_mul _),integral_const_mul,integral_const_mul]
    rfl
  refine ⟨m,?_⟩
  conv_lhs => simp only [moment,sub_mul]
  change (∫ i, g*y i - (f*y) i ∂P) = _
  rw [integral_sub (hy.const_mul _) prod,integral_const_mul]
  change g*mean P y - mean P (f*y) = _
  rw [m,pair,variance hf hs]
  ring

/-- T and C are the two conditional laws of the row, including its
    potential outcomes. The restrictions are the same under both laws.
    Only the observed arm needs a cross moment with its score. -/
structure Means (P : Measure Ω) (H : MeasurableSpace Ω) (f u v : Ω → ℝ)
    (a b c d : ℝ) : Prop where
  first : Integrable f P
  second : Integrable (f*f) P
  control : Integrable u P
  treated : Integrable v P
  base : P[u|H] =ᵐ[P] fun i => a+b*f i
  active : P[v|H] =ᵐ[P] fun i => c+d*f i

variable {T C : Measure Ω} [IsProbabilityMeasure T] [IsProbabilityMeasure C]
    {u v : Ω → ℝ} {a b c d : ℝ}

/-- No finite-support restriction. The first two equations are
    orthogonality of D-f to one and f. The third is the partialled
    outcome score. Outcomes observed in T and C are v and u. -/
theorem causal (le : H ≤ M) (mf : StronglyMeasurable[H] f)
    (t : Means T H f u v a b c d) (z : Means C H f u v a b c d)
    (pt : Integrable (f*v) T) (pc : Integrable (f*u) C)
    (ρ τ : ℝ) (intercept : ρ*(1-mean T f) = (1-ρ)*mean C f)
    (normal : ρ*moment T 1 f f+(1-ρ)*moment C 0 f f = 0)
    (out : ρ*moment T 1 f v+(1-ρ)*moment C 0 f u = τ*(ρ*(1-mean T f)))
    (rank : 0 < ρ*spread T f + (1-ρ)*spread C f) :
    let w := (1-ρ)*spread C f / (ρ*spread T f + (1-ρ)*spread C f)
    τ = w*mean T (v-u)+(1-w)*mean C (v-u) := by
  intro w
  obtain ⟨mt,ht⟩ := linear le mf t.first t.second t.treated pt c d 1 t.active
  obtain ⟨mc,hc⟩ := linear le mf z.first z.second z.control pc a b 0 z.base
  have missing (Q : Measure Ω) [IsProbabilityMeasure Q] (x : Ω → ℝ)
      (A B : ℝ) (hi : Integrable f Q) (h : Q[x|H] =ᵐ[Q] fun i => A+B*f i) :
      mean Q x = A+B*mean Q f := by
    unfold mean
    rw [← integral_condExp (f := x) le,integral_congr_ae h,
      integral_add (integrable_const _) (hi.const_mul B),integral_const_mul]
    simp
  have att : mean T (v-u) = mean T v - (mean C u + b*(mean T f-mean C f)) := by
    rw [show mean T (v-u) = mean T v - mean T u from integral_sub t.treated t.control,
      missing T u a b t.first t.base,mc]
    ring
  have atu : mean C (v-u) = mean T v + d*(mean C f-mean T f) - mean C u := by
    rw [show mean C (v-u) = mean C v - mean C u from integral_sub z.treated z.control,
      missing C v c d z.first z.active,mt]
    ring
  rw [att,atu]
  rw [projected t.first t.second,projected z.first z.second,zero_sub] at normal
  rw [ht,hc,zero_sub] at out
  exact Projection.mixture ρ _ _ _ _ _ _ d b τ intercept normal out rank.ne'

end TopicsLean.PopulationMix
