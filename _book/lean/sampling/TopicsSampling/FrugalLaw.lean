module
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace TopicsSampling.Frugal
noncomputable section

def normal := gaussianReal 0 1

theorem baseline : HasLaw id normal normal := ⟨measurable_id.aemeasurable,Measure.map_id⟩

theorem assignment (x : ℝ) :
    HasLaw (fun e => x/2+e) (gaussianReal (x/2) 1) normal := by
  simpa [normal] using gaussianReal_const_add baseline (x/2)

def rho (b : ℝ) := 2/(1+exp (-b))-1
def scale (b : ℝ) := √(1-rho b ^ 2)

theorem admissible (b : ℝ) : -1 < rho b ∧ rho b < 1 := by
  unfold rho
  have h := exp_pos (-b)
  constructor
  · linarith [show (0:ℝ) < 2/(1+exp (-b)) by positivity]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
    linarith

theorem positive (b : ℝ) (hb : 0 < b) : 0 < rho b := by
  unfold rho
  rw [sub_pos,lt_div_iff₀ (by positivity)]
  linarith [exp_lt_one_iff.mpr (neg_neg_of_pos hb)]

theorem unitVariance (b : ℝ) : rho b ^ 2 + scale b ^ 2 = 1 := by
  obtain ⟨l,h⟩ := admissible b
  unfold scale
  rw [sq_sqrt (by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+rho b by linarith)])]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X U : Ω → ℝ}

theorem intervention (a b : ℝ) (x : HasLaw X normal P) (u : HasLaw U normal P)
    (i : IndepFun X U P) :
    HasLaw (fun w => (a-1)/2+(rho b*X w+scale b*U w))
      (gaussianReal ((a-1)/2) 1) P := by
  have h : IndepFun (fun w => rho b*X w) (fun w => scale b*U w) P :=
    i.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have e := gaussianReal_add_gaussianReal_of_indepFun h
    (gaussianReal_const_mul x (rho b)) (gaussianReal_const_mul u (scale b))
  have v : NNReal.mk (rho b^2) (sq_nonneg _) + NNReal.mk (scale b^2) (sq_nonneg _) = 1 := by
    ext
    simpa using unitVariance b
  have l : HasLaw (fun w => rho b*X w+scale b*U w) normal P := by
    refine ⟨(measurable_const.aemeasurable.mul x.aemeasurable).add
      (measurable_const.aemeasurable.mul u.aemeasurable),?_⟩
    simpa [normal,v,Pi.add_def] using e
  simpa [normal] using gaussianReal_const_add l ((a-1)/2)

theorem adjusted (x a b : ℝ) :
    (∫ u, (a-1)/2+rho b*x+scale b*u ∂normal) = (a-1)/2+rho b*x := by
  have h : Integrable (fun u => u) normal := (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  unfold normal at *
  rw [integral_add (integrable_const _) (h.const_mul _),integral_const_mul,
    integral_id_gaussianReal,integral_const,probReal_univ]
  simp

theorem plasmode (a x y z u b : ℝ) :
    let r := rho b
    let s := scale b
    3200 - 500*a + 400*(r*x + s*(r*y + s*(r*z + s*u))) =
      3200 - 500*a + 400*(r*x + s*r*y + s^2*r*z + s^3*u) := by
  dsimp
  ring

end
end TopicsSampling.Frugal
