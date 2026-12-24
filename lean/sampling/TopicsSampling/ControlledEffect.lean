module
public import TopicsSampling.ExposureIPW
public import TopicsSampling.TiltGradient

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
namespace TopicsSampling.Mediator
noncomputable section
variable {Ω : Type*} {G : MeasurableSpace Ω} [M : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- D denotes treatment at a given level, H the joint treatment and
    mediator event, and T the controlled potential outcome. The first
    equality is treatment mean exchangeability. The second states that
    selecting the mediator after selecting treatment leaves the mean
    unchanged, written after multiplying by both probabilities. -/
theorem sequential (D H T Y : Ω → ℝ)
    (_it : Integrable T P) (_id : Integrable (D*T) P) (_ih : Integrable (H*T) P)
    (t : P[D*T | G] =ᵐ[P] P[D | G]*P[T | G])
    (m : P[D | G]*P[H*T | G] =ᵐ[P] P[H | G]*P[D*T | G])
    (d : ∀ᵐ w ∂P, 0 < P[D | G] w)
    (cons : H*Y =ᵐ[P] H*T) :
    P[H*Y | G] =ᵐ[P] P[H | G]*P[T | G] := by
  filter_upwards [condExp_congr_ae (m:=G) cons,t,m,d] with w a b c e
  rw [a]
  rw [Pi.mul_apply,Pi.mul_apply,b,Pi.mul_apply] at c
  rw [Pi.mul_apply]
  exact mul_left_cancel₀ e.ne' (c.trans (by ring))

theorem gformula {H Y T q : Ω → ℝ} (g : G ≤ M)
    (_it : Integrable T P) (_iy : Integrable (H*Y) P)
    (exchange : P[H*Y | G] =ᵐ[P] P[H | G]*P[T | G])
    (qfit : P[H*Y | G] =ᵐ[P] P[H | G]*q)
    (pos : ∀ᵐ w ∂P, 0 < P[H | G] w) :
    Integrable q P ∧ q =ᵐ[P] P[T | G] ∧ (∫ w, q w ∂P) = ∫ w, T w ∂P := by
  have e : q =ᵐ[P] P[T | G] := by
    filter_upwards [exchange,qfit,pos] with w a b c
    exact mul_left_cancel₀ c.ne' (b.symm.trans a)
  exact ⟨integrable_condExp.congr e.symm,e,(integral_congr_ae e).trans (integral_condExp g)⟩

/-- A working regression m and a working reciprocal joint probability
    b. The remaining conditional bias is a product of errors. -/
theorem bias {H Y T m b : Ω → ℝ} (g : G ≤ M)
    (_it : Integrable T P)
    (exchange : P[H*Y | G] =ᵐ[P] P[H | G]*P[T | G])
    (mm : StronglyMeasurable[G] m) (mb : StronglyMeasurable[G] b)
    (im : Integrable m P) (ih : Integrable H P) (iy : Integrable (H*Y) P)
    (im' : Integrable (m*H) P) (ib : Integrable (b*(H*Y-m*H)) P) :
    P[m + b*(H*Y-m*H) | G] - P[T | G] =ᵐ[P]
      (1-b*P[H | G])*(m-P[T | G]) := by
  have a := condExp_mul_of_stronglyMeasurable_left mb ib (iy.sub im')
  have c := condExp_mul_of_stronglyMeasurable_left mm im' ih
  filter_upwards [exchange,condExp_add im ib G,a,c,condExp_sub iy im' G] with w f l u v s
  rw [Pi.sub_apply,l,Pi.add_apply,condExp_of_stronglyMeasurable g mm im,u,
    Pi.mul_apply,s,Pi.sub_apply,f,v]
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
  ring

omit [IsProbabilityMeasure P] in
/-- Point interventions on a nonatomic mediator cannot be recovered
    by keeping an equality indicator and substituting a density. -/
theorem singleton {X : Ω → ℝ} [NullSingletonClass (P.map X)]
    (h : AEMeasurable X P) (x : ℝ) (f : Ω → ℝ) :
    (∫ w, if X w = x then f w else 0 ∂P) = 0 := by
  have a : P {w | X w = x} = 0 := by
    change P (X ⁻¹' {x}) = 0
    rw [← Measure.map_apply_of_aemeasurable h (measurableSet_singleton _),measure_singleton]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_iff.mpr (show P {w | ¬ X w ≠ x} = 0 by simpa)] with w b
  simp [b]

end
end TopicsSampling.Mediator
