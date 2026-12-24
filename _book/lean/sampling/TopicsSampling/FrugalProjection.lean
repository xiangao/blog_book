module
public import TopicsSampling.Innovation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

@[expose] public section
open Real MeasureTheory ProbabilityTheory
namespace TopicsSampling.Frugal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X U : Ω → ℝ}

/-- Gaussian regression against every square-integrable test of kX+U. -/
theorem regression (k : ℝ) (ind : IndepFun X U P) (gx : HasGaussianLaw X P) (gu : HasGaussianLaw U P)
    (mx : ∫ w, X w ∂P = 0) (mu : ∫ w, U w ∂P = 0)
    (vx : Var[X;P] = 1) (vu : Var[U;P] = 1) :
    let v := fun w => k*X w+U w
    ∀ f : ℝ → ℝ, Measurable f → MemLp (f ∘ v) 2 P →
      (∫ w, X w*f (v w) ∂P) = (k/(k^2+1))*∫ w, v w*f (v w) ∂P := by
  intro v
  let r := fun w => X w-(k/(k^2+1))*v w
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1-(k/(k^2+1))*(k*p.1+p.2),k*p.1+p.2)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring
      cont := by fun_prop }
  have g : HasGaussianLaw (fun w => (r w,v w)) P := (ind.hasGaussianLaw gx gu).map L
  have m : ∫ w, v w ∂P = 0 := by
    unfold v
    rw [integral_add (gx.integrable.const_mul _) gu.integrable,integral_const_mul,mx,mu]
    ring
  have s : Var[v;P] = k^2+1 := by
    unfold v
    have i : IndepFun (fun w => k*X w) U P := ind.comp (measurable_const.mul measurable_id) measurable_id
    rw [i.variance_fun_add (gx.memLp_two.const_mul _) gu.memLp_two,variance_const_mul,vx,vu]
    ring
  have xy : cov[X,v;P] = k := by
    change cov[X,(fun w => k*X w) + U;P] = k
    rw [covariance_add_right gx.memLp_two (gx.memLp_two.const_mul _) gu.memLp_two,
      covariance_const_mul_right,covariance_self gx.aemeasurable,vx,
      ind.covariance_eq_zero gx.memLp_two gu.memLp_two]
    norm_num
  have z : cov[r,v;P] = 0 := by
    unfold r
    rw [covariance_fun_sub_left gx.memLp_two (g.snd.memLp_two.const_mul _) g.snd.memLp_two,
      xy,covariance_const_mul_left,covariance_self g.snd.aemeasurable,s]
    rw [div_mul_cancel₀ k (by positivity : k^2+1 ≠ 0),sub_self]
  intro f hf hi
  have i : IndepFun r (f ∘ v) P := (g.indepFun_of_covariance_eq_zero z).comp measurable_id hf
  have e := i.integral_mul_eq_mul_integral g.fst.integrable.aestronglyMeasurable hi.aestronglyMeasurable
  have mr : ∫ w, r w ∂P = 0 := by
    unfold r
    rw [integral_sub gx.integrable (g.snd.integrable.const_mul _),integral_const_mul,mx,m]
    ring
  rw [mr,zero_mul] at e
  have eq : r*(f ∘ v) = fun w => X w*f (v w)-(k/(k^2+1))*(v w*f (v w)) := by
    ext w
    simp [r,sub_mul,mul_assoc]
  have h : Integrable (fun w => X w*f (v w)) P := gx.memLp_two.integrable_mul hi
  have k : Integrable (fun w => v w*f (v w)) P := g.snd.memLp_two.integrable_mul hi
  rw [eq,integral_sub h (k.const_mul _),integral_const_mul] at e
  exact sub_eq_zero.mp e
/-- Conditional mean of the omitted part b X + c U + N given
    the centered history v. The last innovation has mean zero. -/
theorem omitted (k b c : ℝ) (ind : IndepFun X U P) (gx : HasGaussianLaw X P)
    (gu : HasGaussianLaw U P) (mx : ∫ w, X w ∂P = 0) (mu : ∫ w, U w ∂P = 0)
    (vx : Var[X;P] = 1) (vu : Var[U;P] = 1)
    {N : Ω → ℝ} (ni : Integrable N P) (mn : ∫ w, N w ∂P = 0) :
    let v := fun w => k*X w+U w
    IndepFun N v P → ∀ f : ℝ → ℝ, Measurable f → MemLp (f ∘ v) 2 P →
      (∫ w, (b*X w+c*U w+N w)*f (v w) ∂P) =
      ((b*k+c)/(k^2+1))*∫ w, v w*f (v w) ∂P := by
  intro v n f mf hi
  have i : IndepFun N (f ∘ v) P := n.comp measurable_id mf
  have e := i.integral_mul_eq_mul_integral ni.aestronglyMeasurable hi.aestronglyMeasurable
  rw [mn,zero_mul] at e
  have x : Integrable (fun w => X w*f (v w)) P := gx.memLp_two.integrable_mul hi
  have y : Integrable (fun w => v w*f (v w)) P :=
    ((gx.memLp_two.const_mul k).add gu.memLp_two).integrable_mul hi
  have eq : (fun w => (b*X w+c*U w+N w)*f (v w)) =
      fun w => ((b-c*k)*(X w*f (v w))+c*(v w*f (v w)))+(N*(f ∘ v)) w := by
    ext w
    simp [v]
    ring
  have h : Integrable (N*(f ∘ v)) P := i.integrable_mul ni (hi.integrable (by norm_num))
  have reg : (∫ w, X w*f (v w) ∂P) = (k/(k^2+1))*∫ w, v w*f (v w) ∂P :=
    regression k ind gx gu mx mu vx vu f mf hi
  have j : Integrable (fun w => (b-c*k)*(X w*f (v w))+c*(v w*f (v w))) P :=
    (x.const_mul _).add (y.const_mul _)
  rw [eq,integral_add j h,e,
    integral_add (x.const_mul _) (y.const_mul _),integral_const_mul,integral_const_mul,reg]
  field_simp
  ring

theorem unadjusted (r : ℝ) : (1:ℝ)/2+(r*(1/2)+0)/((1/2)^2+1) = 1/2+2*r/5 := by ring

theorem correction (k r s : ℝ) (hk : 0 < k) (hr : 0 < r) (hs : 0 ≤ s) :
    0 < (r*k+s*r)/(k^2+1) := by positivity

end
end TopicsSampling.Frugal
