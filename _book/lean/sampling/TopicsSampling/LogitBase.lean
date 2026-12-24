module
public import TopicsSampling.Delta

@[expose] public section
namespace TopicsSampling.Logit
-- The scalar definitions and derivative proofs from TopicsLean/Logit.lean.
noncomputable def prob (z : ℝ) := (1 + Real.exp (-z))⁻¹
noncomputable def density (z : ℝ) := prob z * (1 - prob z)
noncomputable def curve (z : ℝ) := density z * (1 - 2 * prob z)

theorem probabilityDerivative (z : ℝ) : HasDerivAt prob (density z) z := by
  have ne : 1 + Real.exp (-z) ≠ 0 := by positivity
  have h := ((((hasDerivAt_id' z).neg).exp).const_add 1).inv ne
  unfold prob density
  unfold prob
  convert h using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem densityDerivative (z : ℝ) : HasDerivAt density (curve z) z := by
  have dh := probabilityDerivative z
  unfold density curve
  convert dh.mul (dh.const_sub 1) using 1
  ring
end TopicsSampling.Logit
