import TopicsLean.Censor

open Real ProbabilityTheory CausalEconometrics.PoissonIV TopicsLean.Probit
namespace TopicsLean.Censor
noncomputable section

def mills (x : ℝ) := gaussianPDFReal 0 1 x / Φ x
def change (x : ℝ) := -mills x*(x+mills x)

theorem rate (x : ℝ) : HasDerivAt mills (change x) x ∧
    -1 < change x ∧ change x < 0 := by
  have d : HasDerivAt mills (change x) x :=
    millsDerivative _ _ _ (standardNormalScore x).1 (cdfDerivative x)
      (standardNormalScore x).2.2
  have q : -1 < deriv mills x ∧ deriv mills x < 0 := standardNormalMillsStrict x
  rw [d.deriv] at q
  exact ⟨d,q⟩

def normDose (y m l : ℝ) := (y-m)/exp l
def predict (m l : ℝ) := m-exp l*mills (normDose 0 m l)

variable {m l : ℝ → ℝ} {x a b : ℝ}

theorem innovation (y : ℝ) (dm : HasDerivAt m a x) (dl : HasDerivAt l b x) :
    HasDerivAt (fun t => normDose y (m t) (l t))
      (-a/exp (l x)-normDose y (m x) (l x)*b) x := by
  unfold normDose
  convert (dm.const_sub y).div dl.exp (exp_pos _).ne' using 1
  field_simp
  ring

/-- The mass contribution, in location and log scale. -/
theorem atomScore (dm : HasDerivAt m a x) (dl : HasDerivAt l b x) :
    let u := normDose 0 (m x) (l x)
    HasDerivAt (fun t => log (Φ (normDose 0 (m t) (l t))))
      (a*((predict (m x) (l x)-m x)/(exp (l x))^2) - b*u*mills u) x := by
  intro u
  have h₀ : HasDerivAt (fun t => Φ (normDose 0 (m t) (l t)))
      (gaussianPDFReal 0 1 u * (-a/exp (l x)-u*b)) x :=
    (TopicsLean.Probit.cdfDerivative u).comp_of_eq x (innovation 0 dm dl) rfl
  have h := h₀.log (show Φ u ≠ 0 from (standardNormalScore u).2.2.ne')
  convert h using 1
  unfold predict
  change a*((m x-exp (l x)*mills u-m x)/exp (l x)^2)-b*u*mills u = _
  simp only [mills,Function.comp_apply]
  have hp : Φ u ≠ 0 := (standardNormalScore u).2.2.ne'
  dsimp only [u] at *
  field_simp
  ring

/-- Positive rows contribute log densities up to a constant. -/
theorem densityScore (y : ℝ) (dm : HasDerivAt m a x) (dl : HasDerivAt l b x) :
    HasDerivAt (fun t => -l t - (normDose y (m t) (l t))^2/2)
      (a*((y-m x)/(exp (l x))^2) + b*((normDose y (m x) (l x))^2-1)) x := by
  convert dl.neg.sub (((innovation y dm dl).pow 2).div_const 2) using 1
  simp only [normDose]
  field_simp
  ring

/-- Sensitivity of the generated regressor on a censored row. -/
theorem generated (dm : HasDerivAt m a x) (dl : HasDerivAt l b x) :
    let u := normDose 0 (m x) (l x)
    HasDerivAt (fun t => predict (m t) (l t))
      (a*(1+change u) + b*exp (l x)*(u*change u-mills u)) x := by
  intro u
  convert dm.sub (dl.exp.mul ((rate u).1.comp x (innovation 0 dm dl))) using 1
  simp only [Function.comp_apply]
  dsimp only [u]
  field_simp
  ring

theorem jump (m l d : ℝ) (hd : 0 < d) :
    let u := normDose 0 m l
    0 < -d*predict m l ∧
    HasDerivAt (fun z => -d*predict z l) (-d*(1+change u)) m ∧
    -d < -d*(1+change u) ∧ -d*(1+change u) < 0 := by
  intro u
  have h : predict m l < 0 := by
    simpa [predict,mills,normDose] using (truncated m (exp l) (exp_pos _)).2
  have k := (rate u).2
  refine ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos hd) h,?_,
    by nlinarith [mul_neg_of_pos_of_neg hd k.2],by nlinarith [mul_pos hd (sub_pos.mpr k.1)]⟩
  simpa [u] using (generated (hasDerivAt_id' m) (hasDerivAt_const m l)).const_mul (-d)

end
end TopicsLean.Censor
