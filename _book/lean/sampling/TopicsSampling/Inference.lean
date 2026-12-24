module
public import TopicsSampling.Diagonal
public import TopicsSampling.Student

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.Ratio
variable {Ω S G : Type*} [Fintype G]

/-- n times HC1 for a cell contrast with k fitted coefficients. -/
noncomputable def scaledHC1 (X : ℕ → Ω → S) (u d : G → S → ℝ) (v : G → ℝ)
    (k : ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (n:ℝ) / (n - (k:ℝ)) * ∑ j, v j ^ 2 * plug X (u j) (d j) n ω

variable [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}

set_option maxHeartbeats 1000000 in
/-- Chapter 1. For disjoint indicator cells with positive probabilities,
    finite second moments and a nondegenerate contrast, the studentized
    statistic converges to a standard normal law. Use k = 4 and signs
    (+1,-1,-1,+1) for the saturated binary interaction. -/
theorem inference [DecidableEq G]
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {u d : G → S → ℝ} {p m : G → ℝ} (v : G → ℝ) (k : ℕ)
    (hu : ∀ j, Measurable (u j)) (hd : ∀ j, Measurable (d j))
    (iu : ∀ j, Integrable (u j ∘ X 0) P) (idn : ∀ j, Integrable (d j ∘ X 0) P)
    (bin : ∀ j s, d j s = 0 ∨ d j s = 1)
    (off : ∀ j s, d j s = 0 → u j s = 0)
    (apart : ∀ s i j, i ≠ j → d i s = 0 ∨ d j s = 0)
    (pos : ∀ j, 0 < p j) (mass : ∀ j, ∫ ω, d j (X 0 ω) ∂P = p j)
    (target : ∀ j, ∫ ω, u j (X 0 ω) ∂P = p j * m j)
    (mom : ∀ j, MemLp (influence (u j) (d j) (p j) (m j) ∘ X 0) 2 P)
    (nondeg : 0 < ∑ j, v j ^ 2 *
      ∫ ω, influence (u j) (d j) (p j) (m j) (X 0 ω) ^ 2 ∂P) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      (Real.sqrt n * ∑ j, v j * (fit X (u j) (d j) n ω - m j)) /
        Real.sqrt (scaledHC1 X u d v k n ω))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  let Y := score u d p m ∘ X 0
  let q := fun j => ∫ ω, Y ω j ^ 2 ∂P
  have nn : 0 ≤ q := fun j => integral_nonneg (fun _ => sq_nonneg _)
  have mY : MemLp Y 2 P := MemLp.of_eval_piLp fun j => mom j
  have z : ∀ j, ∫ ω, Y ω j ∂P = 0 :=
    fun j => centered (iu j) (idn j) (mass j) (target j)
  have disj : ∀ ω i j, i ≠ j → Y ω i * Y ω j = 0 := by
    intro ω i j hij
    rcases apart (X 0 ω) i j hij with hi|hj
    · simp [Y,score,influence,hi,off i _ hi]
    · simp [Y,score,influence,hj,off j _ hj]
  have clt := contrast ind ident v hu hd iu idn pos mass target mY (diagonal q)
    (PosSemidef.diagonal nn) (disjointVariance Y mY z disj)
  refine student (V := scaledHC1 X u d v k) clt (gaussianContrast v q nn) ?_ ?_ nondeg
  · exact fun n => aemeasurable_const.mul
      (Finset.aemeasurable_fun_sum univ fun j _ =>
        aemeasurable_const.mul (plugMeas ident (hu j) (hd j) n))
  · have hv : ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n => plug X (u j) (d j) n ω) atTop
        (𝓝 (q j)) := ae_all_iff.mpr fun j =>
      plugLimit ind ident (hu j) (hd j) (iu j) (idn j) (bin j) (off j)
        (pos j) (mass j) (target j) (mom j)
    filter_upwards [hv] with ω h
    have ha := (adjustment k).mul (tendsto_finsetSum univ
      (fun j _ => (h j).const_mul (v j ^ 2)))
    rw [one_mul] at ha
    exact ha

end TopicsSampling.Ratio
