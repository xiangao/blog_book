module
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
namespace TopicsSampling.Control
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E C : Ω → ℝ}

theorem threshold (u s : ℝ) (hs : 0 < s)
    (law : HasLaw E (gaussianReal 0 (.mk (s^2) (sq_nonneg _))) P) :
    P {w | 0 < u+E w} = gaussianReal 0 1 (Iio (u/s)) := by
  have h := gaussianReal_div_const (gaussianReal_neg law) s
  have nz : NNReal.mk (s^2) (sq_nonneg _) ≠ 0 := by
    have a : 0 < (⟨s^2,sq_nonneg _⟩ : ℝ≥0) := by
      change (0:ℝ) < s^2
      positivity
    exact a.ne'
  rw [neg_zero,zero_div,div_self nz] at h
  rw [← h.map_eq,Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Iio]
  congr 1
  ext w
  simp only [mem_ofPred_eq,mem_preimage,mem_Iio,Pi.neg_apply,div_lt_div_iff_of_pos_right hs]
  constructor <;> intro k <;> linarith

theorem integrated (u : ℝ) (ind : IndepFun E C P)
    (e : HasLaw E (gaussianReal 0 1) P) (c : HasLaw C (gaussianReal 0 (1/4)) P) :
    P {w | 0 < u+C w+E w} = gaussianReal 0 1 (Iio (u/sqrt (5/4))) := by
  have g : HasLaw (E+C) (gaussianReal 0 (.mk (sqrt (5/4)^2) (sq_nonneg _))) P := by
    refine ⟨e.aemeasurable.add c.aemeasurable,?_⟩
    rw [gaussianReal_add_gaussianReal_of_indepFun ind e c,zero_add]
    congr 1
    ext
    change ((↑(1+(1/4:ℝ≥0))):ℝ) = sqrt (5/4)^2
    rw [sq_sqrt (by norm_num)]
    norm_num
  rw [← threshold u _ (by positivity) g]
  simp only [Pi.add_apply]
  congr 1
  ext
  simp only [mem_ofPred_eq]
  constructor <;> intro h <;> linarith

end TopicsSampling.Control
