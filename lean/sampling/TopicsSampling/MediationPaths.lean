module
public import TopicsSampling.NaturalPaths
public import TopicsSampling.FoldVariance

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace TopicsSampling.Mediator
noncomputable section

/-- Outcome mean a A + b M + k A M. At k=0 and m1-m0=c,
    both decompositions reduce to direct a and indirect b*c. -/
theorem alternatives (a b k m0 m1 : ℝ) :
    a+(b+k)*m1-b*m0 = (a+k*m0)+(b+k)*(m1-m0) ∧
    a+(b+k)*m1-b*m0 = (a+k*m1)+b*(m1-m0) := by
  constructor <;> ring

/-- In a binary intermediate stratum the difference between keeping the
    observed pairing and drawing independently is a covariance. -/
theorem brokenPair (p k0 k1 y00 y01 y10 y11 : ℝ) :
    let r := (1-p)*k0+p*k1
    (1-p)*((1-k0)*y00+k0*y01) + p*((1-k1)*y10+k1*y11) -
      ((1-p)*((1-r)*y00+r*y01) + p*((1-r)*y10+r*y11)) =
      p*(1-p)*(k1-k0)*((y11-y10)-(y01-y00)) := by
  dsimp
  ring

/-- The randomized indirect contrast and the own-mediator contrast
    use the product of the means and the mean of the products. -/
theorem difference {I : Type*} [Fintype I] (p d r : I → ℝ)
    (h : ∑ i, p i = 1) :
    let Δ := ∑ i, p i*d i
    let R := ∑ i, p i*r i
    (∑ i, p i*d i*r i)-Δ*R = ∑ i, p i*(d i-Δ)*(r i-R) := by
  intro Δ R
  have a : ∑ i, p i*(d i-Δ) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h,one_mul,Δ,sub_self]
  conv_rhs =>
    arg 2; ext i
    rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,a,zero_mul,sub_zero]
  simp only [mul_sub,sub_mul,sum_sub_distrib]
  have e : (∑ i, p i*Δ*r i) = Δ*R := by
    unfold R
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e]

/- Estimating the distribution of a binary mediator under treatment b
    can use the same conditional argument as the treatment step. -/
variable {Ω : Type*} {G : MeasurableSpace Ω} [M : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem mediatorLaw (A T Y : Ω → ℝ) (cons : A*Y =ᵐ[P] A*T)
    (ex : P[A*T | G] =ᵐ[P] P[A | G]*P[T | G])
    (pos : ∀ᵐ x ∂P, 0 < P[A | G] x) :
    P[A*Y | G] / P[A | G] =ᵐ[P] P[T | G] := by
  filter_upwards [condExp_congr_ae (m:=G) cons,ex,pos] with x a e p
  rw [Pi.div_apply,a,e,Pi.mul_apply,mul_div_cancel_left₀ _ p.ne']

theorem nestedBinary (D Y0 Y1 : Ω → ℝ) (g : G ≤ M)
    (h0 : P[D*Y0 | G] =ᵐ[P] P[D | G]*P[Y0 | G])
    (h1 : P[D*Y1 | G] =ᵐ[P] P[D | G]*P[Y1 | G])
    (i : Integrable Y0 P) (i0 : Integrable (D*Y0) P) (i1 : Integrable (D*Y1) P) :
    (∫ x, (1-D x)*Y0 x + D x*Y1 x ∂P) =
      ∫ x, (1-P[D | G] x)*P[Y0 | G] x + P[D | G] x*P[Y1 | G] x ∂P := by
  have eq : (fun x => (1-D x)*Y0 x + D x*Y1 x) = Y0-D*Y0+D*Y1 := by
    funext x
    simp [sub_mul]
  rw [eq,← integral_condExp (μ:=P) (f:=Y0-D*Y0+D*Y1) g]
  apply integral_congr_ae
  filter_upwards [h0,h1,condExp_add (i.sub i0) i1 G,condExp_sub i i0 G] with x a b c d
  rw [c,Pi.add_apply,d,Pi.sub_apply,a,b]
  simp [sub_mul]

end
end TopicsSampling.Mediator
