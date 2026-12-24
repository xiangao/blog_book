module
public import TopicsSampling.TiltDerivative

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace TopicsSampling.Tilt
variable {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : MeasurableSpace Ω} {W R m S : Ω → ℝ}

structure Score (P : Measure Ω) (S : Ω → ℝ) : Prop where
  int : Integrable S P
  size : ∀ᵐ x ∂P, |S x| ≤ 1
  zero : ∫ x, S x ∂P = 0

omit [IsProbabilityMeasure P] in
theorem product (h : Score P S) (i : Integrable W P) : Integrable (W*S) P :=
  i.mul_bdd h.int.aestronglyMeasurable (by simpa using h.size : ∀ᵐ x ∂P, ‖S x‖ ≤ 1)

theorem pathLaw (h : Score P S) (t : ℝ) (a : |t| < 1/2) :
    (∀ᵐ x ∂P, 0 < 1+t*S x) ∧ (∫ x, 1+t*S x ∂P) = 1 := by
  constructor
  · filter_upwards [h.size] with x hx
    linarith [(safe _ _ hx a).1]
  · rw [integral_add (integrable_const _) (h.int.const_mul _),integral_const_mul,h.zero]
    simp

omit [IsProbabilityMeasure P] in
theorem bounded (h : Score P S) (i : Integrable W P)
    (pos : 0 ≤ᵐ[P] W) (one : P[W | G] =ᵐ[P] 1) :
    ∀ᵐ x ∂P, |P[W*S | G] x| ≤ 1 := by
  have both : ∀ᵐ x ∂P, (-W) x ≤ (W*S) x ∧ (W*S) x ≤ W x := by
    filter_upwards [pos,h.size] with x hx b
    simpa using (abs_le.mp (show |W x*S x| ≤ W x by
      rw [abs_mul,abs_of_nonneg hx]; exact mul_le_of_le_one_right hx b))
  have l := condExp_mono (m:=G) i.neg (product (M:=M) h i) (both.mono fun _ a => a.1)
  have u := condExp_mono (m:=G) (product (M:=M) h i) i (both.mono fun _ a => a.2)
  filter_upwards [l,u,one,condExp_neg (μ:=P) W G] with x a b c e
  rw [e,Pi.neg_apply,c] at a
  rw [c] at b
  exact abs_le.mpr ⟨a,b⟩

omit [IsProbabilityMeasure P] in
theorem perturb (h : Score P S) (i : Integrable W P) (G : MeasurableSpace Ω) (t : ℝ) :
    P[(fun x => W x*(1+t*S x)) | G] =ᵐ[P] P[W | G]+t • P[W*S | G] := by
  have eq : (fun x => W x*(1+t*S x)) = W+t • (W*S) := by
    funext x; simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]; ring
  rw [eq]
  exact (condExp_add i ((product (M:=M) h i).smul t) G).trans
    (EventuallyEq.rfl.add (condExp_smul t _ _))

/-- G records the covariates. For a reflected tilt also include the
    side. W is the normalized exponential likelihood ratio within G,
    m the tilted mean, R = W*(Y-m). The path changes the marginal
    and the conditional law. Conditional normalization cancels the
    common factor E[1+tS|G] in the residual ratio. -/
noncomputable def path (P : Measure Ω) (G : MeasurableSpace Ω) (W R m S : Ω → ℝ) (t : ℝ) :=
  ∫ x, P[(fun y => 1+t*S y) | G] x *
    (m x+P[(fun y => R y*(1+t*S y)) | G] x / P[(fun y => W y*(1+t*S y)) | G] x) ∂P

theorem variation (g : G ≤ M) (h : Score P S) (iw : Integrable W P) (iR : Integrable R P)
    (one : P[W | G] =ᵐ[P] 1) (zero : P[R | G] =ᵐ[P] 0) (m : Ω → ℝ) (t : ℝ) :
    path P G W R m S t = ∫ x, change m (P[R*S | G]) (P[S | G]) (P[W*S | G]) t x ∂P := by
  have a := perturb (M:=M) h (integrable_const (1:ℝ)) G t
  simp only [one_mul,show (fun _ : Ω => (1:ℝ)) = 1 from rfl,one_mul] at a
  have b : P[(1 : Ω → ℝ) | G] = 1 := condExp_const g (1:ℝ)
  apply integral_congr_ae
  filter_upwards [a,perturb (M:=M) h iR G t,perturb (M:=M) h iw G t,one,zero] with x c d e u v
  simp only [change,c,d,e,b,Pi.add_apply,Pi.smul_apply,Pi.one_apply,u,v,
    Pi.zero_apply,smul_eq_mul,zero_add]

/-- Pair the derivative with a bounded score. The tangent class uses
    a unit envelope since any bounded direction can be rescaled. -/
theorem gradient (g : G ≤ M) (iw : Integrable W P) (iR : Integrable R P)
    (im : Integrable m P) (mm : StronglyMeasurable[G] m) (pos : 0 ≤ᵐ[P] W)
    (one : P[W | G] =ᵐ[P] 1) (zero : P[R | G] =ᵐ[P] 0) (h : Score P S) :
    HasDerivAt (path P G W R m S)
      (∫ x, (R x+m x-(∫ y, m y ∂P))*S x ∂P) 0 := by
  have a : ∀ᵐ x ∂P, |P[S | G] x| ≤ 1 := by
    have c : P[(1 : Ω → ℝ) | G] = 1 := condExp_const g (1:ℝ)
    simpa using bounded (M:=M) h (show Integrable (1:Ω → ℝ) P from integrable_const _)
      (Eventually.of_forall fun _ => le_rfl.trans zero_le_one) (EventuallyEq.of_eq c)
  have k := differentiate (M:=M) m (P[R*S | G]) (P[S | G]) (P[W*S | G]) im
    integrable_condExp integrable_condExp integrable_condExp a (bounded (M:=M) h iw pos one)
  have eq := condExp_mul_of_stronglyMeasurable_left mm (product (M:=M) h im) h.int
  have i : Integrable (fun x => m x*P[S | G] x) P := integrable_condExp.congr eq
  have j := (integral_congr_ae eq.symm).trans (integral_condExp g)
  simp only [Pi.mul_apply] at j
  rw [integral_add i integrable_condExp,j,integral_condExp g] at k
  rw [funext (variation (M:=M) g h iw iR one zero m)]
  simp_rw [sub_mul,add_mul]
  erw [integral_sub ((product (M:=M) h iR).add (product (M:=M) h im)) (h.int.const_mul _),
    integral_add (product (M:=M) h iR) (product (M:=M) h im),integral_const_mul,h.zero,mul_zero,sub_zero,add_comm]
  exact k

omit [IsProbabilityMeasure P] in
/-- A normalized exponential weight and its outcome residual.
    H represents the reciprocal conditional normalizer. -/
theorem normalize (w y H : Ω → ℝ) (mw : Integrable w P) (my : Integrable (w*y) P)
    (ih : Integrable (H*w) P) (iy : Integrable (H*(w*y)) P)
    (mh : StronglyMeasurable[G] H) (mm : StronglyMeasurable[G] m)
    (im : Integrable (m*(H*w)) P) (recip : H*P[w | G] =ᵐ[P] 1)
    (mean : H*P[w*y | G] =ᵐ[P] m) :
    P[H*w | G] =ᵐ[P] 1 ∧
    P[(fun x => H x*w x*(y x-m x)) | G] =ᵐ[P] 0 := by
  have a := (condExp_mul_of_stronglyMeasurable_left mh ih mw).trans recip
  have b := (condExp_mul_of_stronglyMeasurable_left mh iy my).trans mean
  have c := condExp_mul_of_stronglyMeasurable_left mm im ih
  have eq : (fun x => H x*w x*(y x-m x)) = H*(w*y)-m*(H*w) := by
    funext x; simp only [Pi.mul_apply,Pi.sub_apply]; ring
  refine ⟨a,?_⟩
  rw [eq]
  filter_upwards [a,b,c,condExp_sub iy im G] with x u v s t
  simp only [t,Pi.sub_apply,s,v,Pi.mul_apply,u,Pi.one_apply,mul_one,sub_self,Pi.zero_apply]

theorem center (g : G ≤ M) (i : Integrable R P) (im : Integrable m P)
    (zero : P[R | G] =ᵐ[P] 0) :
    (∫ x, R x+m x-(∫ y, m y ∂P) ∂P) = 0 := by
  erw [integral_sub (i.add im) (integrable_const _),integral_add i im,
    ← integral_condExp (μ:=P) (f:=R) g,integral_congr_ae zero]
  simp

theorem indicator (E : Set Ω) (h : MeasurableSet[M] E) :
    Score P (fun x => E.indicator (fun _ => (1:ℝ)) x-P.real E) := by
  have i := (integrable_const (μ:=P) (1:ℝ)).indicator h
  refine ⟨i.sub (integrable_const _),?_,?_⟩
  · filter_upwards with x
    have b : P.real E ≤ 1 := measureReal_le_one
    have a : 0 ≤ P.real E := by positivity
    by_cases k : x ∈ E <;> simp only [k,Set.indicator_of_mem,Set.indicator_of_notMem,
      not_false_eq_true,abs_le] <;> constructor <;> linarith
  · rw [integral_sub i (integrable_const _),integral_indicator h,setIntegral_const]
    simp

/-- Centered indicator perturbations identify the entire centered
    gradient. In particular two square-integrable representers for
    the unrestricted model cannot differ on positive mass. -/
theorem unique {f u : Ω → ℝ} (i : Integrable f P) (j : Integrable u P)
    (cf : (∫ x, f x ∂P) = 0) (cu : (∫ x, u x ∂P) = 0)
    (pair : ∀ S, Score P S → (∫ x, f x*S x ∂P) = ∫ x, u x*S x ∂P) :
    f =ᵐ[P] u := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => i.integrableOn)
    (fun _ _ _ => j.integrableOn)
  intro E h _
  have test (v : Ω → ℝ) (iv : Integrable v P) (c : (∫ x, v x ∂P) = 0) :
      (∫ x, v x*(E.indicator (fun _ => (1:ℝ)) x-P.real E) ∂P) = ∫ x in E, v x ∂P := by
    have e : (fun x => v x*(E.indicator (fun _ => (1:ℝ)) x-P.real E)) =
        fun x => E.indicator v x - v x*P.real E := by
      funext x; by_cases k : x ∈ E <;> simp [k,mul_sub]
    rw [e,integral_sub (iv.indicator h) (iv.mul_const _),integral_mul_const,c,
      integral_indicator h,zero_mul,sub_zero]
  rw [← test f i cf,← test u j cu]
  exact pair _ (indicator (P:=P) E h)

end TopicsSampling.Tilt
