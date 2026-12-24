import TopicsLean.PoissonLaw
import TopicsLean.Probit

open Real MeasureTheory ProbabilityTheory Finset
namespace TopicsLean.CountMargins

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The two covariates are independent. The unit effect is independent
    of the combined covariate index. This is a one-period calculation. -/
theorem simulation (x z a : Ω → ℝ)
    (mx : Measurable x) (mz : Measurable z) (ma : Measurable a)
    (hx : P.map x = gaussianReal 20 16) (hz : P.map z = gaussianReal 15 9)
    (ha : P.map a = gaussianReal 0 1) (pair : IndepFun x z P)
    (unit : IndepFun ((0.05:ℝ) • x + (-0.03:ℝ) • z) a P) :
    (∫ ω, exp (0.05*x ω-0.03*z ω) ∂P) = exp 0.57405 ∧
    (∫ ω, exp (0.5+0.05*x ω-0.03*z ω+a ω) ∂P) = exp 1.57405 ∧
    (∫ ω, exp (1.05+a ω) ∂P) = exp 1.55 := by
  let f := (0.05:ℝ) • x
  let g := (-0.03:ℝ) • z
  have mf : Measurable f := mx.const_smul _
  have mg : Measurable g := mz.const_smul _
  have ind : IndepFun f g P := pair.comp
    (show Measurable (fun t : ℝ => (0.05:ℝ) * t) by fun_prop)
    (show Measurable (fun t : ℝ => (-0.03:ℝ) * t) by fun_prop)
  have h : mgf (f+g) P 1 = exp 0.57405 := by
    rw [ind.mgf_add' mf.aestronglyMeasurable mg.aestronglyMeasurable]
    unfold f g
    rw [mgf_smul_left,mgf_smul_left,mgf_gaussianReal hx,mgf_gaussianReal hz,← exp_add]
    norm_num
  have l : mgf (fun ω => 0.5 + (f+g+a) ω) P 1 = exp 1.57405 := by
    rw [mgf_const_add,unit.mgf_add' (mf.add mg).aestronglyMeasurable ma.aestronglyMeasurable,
      h,mgf_gaussianReal ha,← exp_add,← exp_add]
    norm_num
  have k : mgf (fun ω => 1.05 + a ω) P 1 = exp 1.55 := by
    rw [mgf_const_add,mgf_gaussianReal ha,← exp_add]
    norm_num
  refine ⟨?_,?_,by simpa [mgf] using k⟩
  · simpa [mgf,f,g,sub_eq_add_neg] using h
  · simpa [mgf,f,g,sub_eq_add_neg,add_assoc] using l

variable {T : Type*} [Fintype T] [Nonempty T]
open PoissonLaw

/-- Derivative of the normalizer in an arbitrary slope direction. -/
theorem logSum (η d : T → ℝ) :
    HasDerivAt (fun s => log (W fun j => η j + s*d j)) (∑ j, prob η j*d j) 0 := by
  have l (j : T) : HasDerivAt (fun s => exp (η j + s*d j)) (exp (η j)*d j) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (d j)).const_add (η j)).exp
  have h := (HasDerivAt.sum (u := univ) fun j _ => l j).log
    (by simpa using (pos η).ne')
  simpa [W,prob,div_mul_eq_mul_div,← sum_div] using h

/-- Differentiating the conditional objective gives observed minus
    fitted counts times the covariate. -/
theorem scoreSlope (η d : T → ℝ) (y : T → ℕ) :
    HasDerivAt (fun s => score (fun j => η j + s*d j) y)
      (∑ j, ((y j:ℝ)-(∑ t, (y t:ℝ))*prob η j)*d j) 0 := by
  have l (j : T) : HasDerivAt (fun s => (y j:ℝ)*(η j+s*d j)) ((y j:ℝ)*d j) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (d j)).const_add (η j)).const_mul (y j:ℝ)
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  exact (HasDerivAt.sum (u := univ) fun j _ => l j).sub
    ((logSum η d).const_mul (∑ t, (y t:ℝ)))

/-- Reparametrize the unit intercept by log expected total. A direction
    consists of a log total change c and a slope index change d.
    The mixed information term vanishes. -/
theorem splitInfo (η d : T → ℝ) (n c : ℝ) :
    let m := ∑ j, prob η j*d j
    ∑ j, n*prob η j*(c+d j-m)^2 =
      n*c^2 + n*(∑ j, prob η j*(d j-m)^2) := by
  intro m
  have eq (j : T) : n*prob η j*(c+d j-m)^2 =
      (n*c^2-2*n*c*m)*prob η j+2*n*c*(prob η j*d j)+n*(prob η j*(d j-m)^2) := by ring
  simp only [eq,sum_add_distrib,← mul_sum,normalized]
  unfold m
  ring

/-- In coordinates (slope, log total), the inverse log-total information
    is 1/n. This is its contribution to the variance of b times the mean. -/
theorem variation (n b N v : ℝ) (hn : 0 < n) :
    (n/N)^2*v + (b*n/N)^2*(1/n) = (n/N)^2*v + b^2*n/N^2 := by
  by_cases h : N = 0
  · simp [h]
  field_simp
  ring

end TopicsLean.CountMargins
