module
public import TopicsSampling.Innovation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

@[expose] public section
open Real MeasureTheory ProbabilityTheory
namespace TopicsSampling.Count
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X U B V : Ω → ℝ}

def floorCount (v : ℝ) := (⌊exp v⌋ : ℝ)

theorem floorMeas : Measurable floorCount := by
  apply Monotone.measurable
  intro a b hab
  unfold floorCount
  exact_mod_cast Int.floor_mono (exp_le_exp.mpr hab)

theorem finite (law : HasLaw V (gaussianReal 0 5) P) :
    MemLp (floorCount ∘ V) 2 P ∧ 0 < ∫ w, floorCount (V w) ∂P := by
  have val (t : ℝ) : mgf V P t = exp (5*t^2/2) := by simpa using mgf_gaussianReal law t
  have i : MemLp (fun w => exp (V w)) 2 P := by
    refine (memLp_two_iff_integrable_sq (measurable_exp.comp_aemeasurable
      law.aemeasurable).aestronglyMeasurable).mpr ?_
    apply Integrable.of_integral_ne_zero
    have e := val 2
    unfold mgf at e
    simp only [two_mul,exp_add,← sq] at e
    simp only [Function.comp_apply,e]
    exact (exp_pos _).ne'
  have f : MemLp (floorCount ∘ V) 2 P := by
    refine i.mono' (floorMeas.comp_aemeasurable law.aemeasurable).aestronglyMeasurable ?_
    filter_upwards with w
    have nn : 0 ≤ floorCount (V w) := by
      unfold floorCount
      exact_mod_cast Int.floor_nonneg.mpr (exp_pos (V w)).le
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg nn]
    exact Int.floor_le _
  refine ⟨f,?_⟩
  have g := i.integrable (by norm_num)
  have e := val 1
  simp only [mgf,one_mul,one_pow,mul_one] at e
  have h := integral_mono (g.sub (integrable_const (1:ℝ))) (f.integrable (by norm_num))
    (fun w => (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one (exp (V w)))).le)
  simp only [Pi.sub_apply,Function.comp_apply,integral_sub g (integrable_const _),
    e,integral_const,probReal_univ,one_smul] at h
  exact lt_of_lt_of_le (sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num))) h

theorem regression (ind : IndepFun X U P) (gx : HasGaussianLaw X P) (gu : HasGaussianLaw U P)
    (mx : ∫ w, X w ∂P = 0) (mu : ∫ w, U w ∂P = 0)
    (vx : Var[X;P] = 1) (vu : Var[U;P] = 1) :
    let v := fun w => 2*X w+U w
    P.map v = gaussianReal 0 5 ∧
    ∀ f : ℝ → ℝ, Measurable f → MemLp (f ∘ v) 2 P →
      (∫ w, X w*f (v w) ∂P) = (2/5)*∫ w, v w*f (v w) ∂P := by
  intro v
  let r := fun w => X w-(2/5)*v w
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1-(2/5)*(2*p.1+p.2),2*p.1+p.2)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring
      cont := by fun_prop }
  have g : HasGaussianLaw (fun w => (r w,v w)) P := (ind.hasGaussianLaw gx gu).map L
  have m : ∫ w, v w ∂P = 0 := by
    unfold v
    rw [integral_add (gx.integrable.const_mul _) gu.integrable,integral_const_mul,mx,mu]
    ring
  have s : Var[v;P] = 5 := by
    unfold v
    have i : IndepFun (fun w => 2*X w) U P := ind.comp (measurable_const.mul measurable_id) measurable_id
    rw [i.variance_fun_add (gx.memLp_two.const_mul _) gu.memLp_two,variance_const_mul,vx,vu]
    norm_num
  have xy : cov[X,v;P] = 2 := by
    change cov[X,(fun w => 2*X w) + U;P] = 2
    rw [covariance_add_right gx.memLp_two (gx.memLp_two.const_mul _) gu.memLp_two,
      covariance_const_mul_right,covariance_self gx.aemeasurable,vx,
      ind.covariance_eq_zero gx.memLp_two gu.memLp_two]
    norm_num
  have z : cov[r,v;P] = 0 := by
    unfold r
    rw [covariance_fun_sub_left gx.memLp_two (g.snd.memLp_two.const_mul _) g.snd.memLp_two,
      xy,covariance_const_mul_left,covariance_self g.snd.aemeasurable,s]
    norm_num
  constructor
  · have gv : HasGaussianLaw v P := g.snd
    rw [gv.map_eq_gaussianReal,m,s]
    norm_num
  intro f hf hi
  have i : IndepFun r (f ∘ v) P := (g.indepFun_of_covariance_eq_zero z).comp measurable_id hf
  have e := i.integral_mul_eq_mul_integral g.fst.integrable.aestronglyMeasurable hi.aestronglyMeasurable
  have mr : ∫ w, r w ∂P = 0 := by
    unfold r
    rw [integral_sub gx.integrable (g.snd.integrable.const_mul _),integral_const_mul,mx,m]
    ring
  rw [mr,zero_mul] at e
  have eq : r*(f ∘ v) = fun w => X w*f (v w)-(2/5)*(v w*f (v w)) := by
    ext w
    simp [r,sub_mul,mul_assoc]
  have h : Integrable (fun w => X w*f (v w)) P := gx.memLp_two.integrable_mul hi
  have k : Integrable (fun w => v w*f (v w)) P := g.snd.memLp_two.integrable_mul hi
  rw [eq,integral_sub h (k.const_mul _),integral_const_mul] at e
  exact sub_eq_zero.mp e

omit [IsProbabilityMeasure P] in
theorem retained (ind : IndepFun B (fun w => (X w,V w)) P)
    (mb : Integrable B P) (mx : AEMeasurable X P) (mv : AEMeasurable V P)
    (p : 0 < ∫ w, B w ∂P)
    (reg : (∫ w, X w*floorCount (V w) ∂P) = (2/5)*∫ w, V w*floorCount (V w) ∂P) :
    (∫ w, X w*(B w*floorCount (V w)) ∂P)/(∫ w, B w*floorCount (V w) ∂P) =
    (2/5)*(∫ w, V w*floorCount (V w) ∂P)/(∫ w, floorCount (V w) ∂P) := by
  have mf := floorMeas
  have a : IndepFun B (floorCount ∘ V) P := ind.comp measurable_id (mf.comp measurable_snd)
  have b : IndepFun B (fun w => X w*floorCount (V w)) P :=
    ind.comp measurable_id (measurable_fst.mul (mf.comp measurable_snd))
  have c := (mf.comp_aemeasurable mv).aestronglyMeasurable
  simp_rw [mul_left_comm (X _) (B _)]
  change (∫ w, (B*(fun w => X w*floorCount (V w))) w ∂P)/(∫ w, (B*(floorCount ∘ V)) w ∂P) = _
  rw [a.integral_mul_eq_mul_integral mb.aestronglyMeasurable c,
    b.integral_mul_eq_mul_integral mb.aestronglyMeasurable (mx.aestronglyMeasurable.mul c),
    reg,mul_div_mul_left _ _ p.ne']
  rfl

end
end TopicsSampling.Count
