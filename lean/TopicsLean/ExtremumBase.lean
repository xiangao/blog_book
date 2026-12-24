import Mathlib

-- Adapted from Book 1, Extremum.lean lines 8–49.
-- e174400b2756bc6bd98d8fa22b1de2257d8c559439fafe34195d3a817942ead1  Extremum.lean
open Filter MeasureTheory
open scoped Topology
namespace EconometricsGuide.Extremum
variable {Θ : Type*} [PseudoMetricSpace Θ]

/-- Chapters 2 and 5. A separated population minimum and uniform objective
convergence imply consistency for approximate minimizers. The statement
also applies sample-path by sample-path on an almost-sure convergence event. -/
theorem argminLimit (Q : Θ → ℝ) (sample : ℕ → Θ → ℝ) (target : Θ) (est : ℕ → Θ)
    (separated : ∀ ε > 0, ∃ δ > 0, ∀ t, ε ≤ dist t target → Q target + δ ≤ Q t)
    (uniform : ∀ δ > 0, ∀ᶠ n in atTop, ∀ t, |sample n t - Q t| < δ)
    (optimal : ∀ δ > 0, ∀ᶠ n in atTop, sample n (est n) ≤ sample n target + δ) :
    Tendsto est atTop (𝓝 target) := by
  apply Metric.tendsto_nhds.mpr
  intro ε εpos
  obtain ⟨δ, δpos, gap⟩ := separated ε εpos
  have small : 0 < δ/4 := by positivity
  filter_upwards [uniform _ small, optimal _ small] with n close near
  by_contra! far
  have g := gap (est n) far
  have h₁ := (abs_lt.mp (close (est n))).1
  have h₂ := (abs_lt.mp (close target)).2
  linarith

/-- Compactness turns strict identification of a continuous criterion into
the uniform population gap required by the argmin theorem. -/
theorem compactCriterionGap [CompactSpace Θ] (Q : Θ → ℝ) (target : Θ)
    (continuousQ : Continuous Q) (identified : ∀ t, t ≠ target → Q target < Q t) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, ε ≤ dist t target → Q target + δ ≤ Q t := by
  intro ε hε
  let outside := {t : Θ | ε ≤ dist t target}
  have closed : IsClosed outside := isClosed_le continuous_const (continuous_id.dist continuous_const)
  by_cases nonempty : outside.Nonempty
  · obtain ⟨x, hx, minimum⟩ := closed.isCompact.exists_isMinOn nonempty continuousQ.continuousOn
    have ne : x ≠ target := by
      intro same
      change ε ≤ dist x target at hx
      simp [same, not_le.mpr hε] at hx
    refine ⟨Q x - Q target, sub_pos.mpr (identified x ne), fun t ht => ?_⟩
    have h := isMinOn_iff.mp minimum t ht
    linarith
  · exact ⟨1, by norm_num, fun t ht => (nonempty ⟨t, ht⟩).elim⟩
end EconometricsGuide.Extremum
