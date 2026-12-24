module
public import TopicsSampling.ProxyLaw

@[expose] public section
open MeasureTheory Filter

namespace TopicsSampling.Proxy
variable {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : MeasurableSpace Ω}

/-- Conditional bridge residual for the simulated panel. G includes
    both actions and X. The errors need only be centered given G.
    No restriction on the conditional distribution of U is used. -/
theorem lagMean (top : G ≤ M) (A X Z U W Y e f : Ω → ℝ) (k l : ℝ)
    (first : ∀ᵐ i ∂P, W i = 1.5*U i + 0.5*X i + e i + k*Z i)
    (second : ∀ᵐ i ∂P, Y i = W i + 2.5*U i + 2.5*X i + 3*A i + f i + l*Z i)
    (ie : Integrable e P) (iF : Integrable f P) (iz : Integrable Z P)
    (mz : StronglyMeasurable[G] Z) (ce : P[e | G] =ᵐ[P] 0) (cf : P[f | G] =ᵐ[P] 0) :
    P[(fun i => Y i - (3*A i + 8/3*W i + 5/3*X i)) | G] =ᵐ[P]
      (l-5/3*k) • Z := by
  have eq : (fun i => Y i - (3*A i + 8/3*W i + 5/3*X i)) =ᵐ[P]
      f - (5/3 : ℝ) • e + (l-5/3*k) • Z := by
    filter_upwards [first,second] with i w y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, y, w]
    ring
  refine (condExp_congr_ae eq).trans ((condExp_add (iF.sub (ie.smul (5/3 : ℝ)))
    (iz.smul (l-5/3*k)) G).trans ?_)
  rw [condExp_of_stronglyMeasurable top (mz.const_smul _) (iz.smul _)]
  filter_upwards [condExp_sub iF (ie.smul (5/3 : ℝ)) G,
    condExp_smul (5/3 : ℝ) e G (μ:=P),ce,cf] with i d s h t
  simp only [Pi.add_apply,Pi.sub_apply,d,s,Pi.smul_apply,h,t,Pi.zero_apply,
    smul_zero,sub_zero,zero_add]

omit [IsProbabilityMeasure P] in
/-- The two different residuals in the variance calculation. For the
    second regression use D = U minus its linear projection on 1,A,X,Z.
    The structural residual corresponds to (d,b)=(0,-5/3). For the
    second regression (d,b)=(4,1). -/
theorem residualVariance (D e f : Ω → ℝ) (d b : ℝ)
    (iD : MemLp D 2 P) (ie : MemLp e 2 P) (iF : MemLp f 2 P)
    (ef : (∫ i, e i * f i ∂P) = 0) (de : (∫ i, D i * e i ∂P) = 0)
    (df : (∫ i, D i * f i ∂P) = 0) (ve : (∫ i, e i ^ 2 ∂P) = 1)
    (vf : (∫ i, f i ^ 2 ∂P) = 1) :
    (∫ i, (d*D i+b*e i+f i)^2 ∂P) = d^2*(∫ i, D i ^ 2 ∂P)+b^2+1 := by
  have exp : (fun i => (d*D i+b*e i+f i)^2) =
      fun i => d^2 * D i ^ 2 + (b^2 * e i ^ 2 + (f i ^ 2 +
        (2*d*b*(D i*e i) + (2*d*(D i*f i) + 2*b*(e i*f i))))) := by
    funext i; ring
  have a := (ie.integrable_mul iF).const_mul (2*b)
  have c := (iD.integrable_mul iF).const_mul (2*d)
  have h := (iD.integrable_mul ie).const_mul (2*d*b)
  have m := ie.integrable_sq.const_mul (b^2)
  erw [exp,integral_add (iD.integrable_sq.const_mul (d^2))
    (m.add (iF.integrable_sq.add (h.add (c.add a)))),
    integral_add m (iF.integrable_sq.add (h.add (c.add a))),
    integral_add iF.integrable_sq (h.add (c.add a)),integral_add h (c.add a),
    integral_add c a]
  simp only [Pi.mul_apply,integral_const_mul,ef,de,df,ve,vf]
  ring

end TopicsSampling.Proxy
