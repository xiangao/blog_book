module
public import TopicsSampling.ExposureGradient
public import TopicsSampling.Ratio

@[expose] public section
open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology
namespace TopicsSampling.Exposure
noncomputable section

variable {Ω : Type*} {G : MeasurableSpace Ω} [M : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- A is the indicator for a particular pair of own assignment and
    exposure. T is the potential outcome for this pair. No independence
    between members of the same cluster is needed. -/
theorem ipw {A Y T : Ω → ℝ}
    (g : G ≤ M) (_t : Integrable T P) (i : Integrable (A*Y) P)
    (cons : A*Y =ᵐ[P] A*T)
    (exchange : P[A*T | G] =ᵐ[P] P[A | G]*P[T | G])
    (pos : ∀ᵐ x ∂P, 0 < P[A | G] x)
    (iw : Integrable ((P[A | G])⁻¹*(A*Y)) P) :
    (∫ x, A x * Y x / P[A | G] x ∂P) = ∫ x, T x ∂P := by
  have pull := condExp_mul_of_stronglyMeasurable_left
    (stronglyMeasurable_condExp.measurable.inv.stronglyMeasurable) iw i
  have e : P[(P[A | G])⁻¹*(A*Y) | G] =ᵐ[P] P[T | G] := by
    filter_upwards [pull,condExp_congr_ae (m:=G) cons,exchange,pos] with x a b c d
    simp only [a,Pi.mul_apply,Pi.inv_apply,b,c]
    rw [inv_mul_cancel_left₀ d.ne']
  simp_rw [div_eq_inv_mul]
  calc
    _ = ∫ x, ((P[A | G])⁻¹*(A*Y)) x ∂P := rfl
    _ = _ := (integral_condExp g).symm.trans
      ((integral_congr_ae e).trans (integral_condExp g))

variable {J : Type*} [Fintype J]

omit [IsProbabilityMeasure P] in
/-- Signed average of the weighted outcomes over positions and arms.
    The sampling index refers to iid clusters of a common size. -/
theorem marginal {S : Type*} [MeasurableSpace S] {X : ℕ → Ω → S}
    (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (U : J → S → ℝ) (v τ : J → ℝ) (m : ∀ j, Measurable (U j))
    (i : ∀ j, Integrable (U j ∘ X 0) P)
    (mean : ∀ j, ∫ x, U j (X 0 x) ∂P = τ j) :
    ∀ᵐ x ∂P, Tendsto (fun n => ∑ j, v j * Ratio.avg X (U j) n x)
      atTop (𝓝 (∑ j, v j*τ j)) := by
  have a : ∀ᵐ x ∂P, ∀ j, Tendsto (fun n => Ratio.avg X (U j) n x)
      atTop (𝓝 (τ j)) := by
    apply ae_all_iff.mpr
    intro j
    rw [← mean j]
    exact Ratio.average ind idn (m j) (i j)
  filter_upwards [a] with x h
  exact tendsto_finsetSum univ fun j _ => (h j).const_mul _

omit [IsProbabilityMeasure P] in
/-- Decomposition of the second moment of a centered cluster score
    into a baseline component and the exposure residuals. -/
theorem bound (B : Ω → ℝ) (R : J → Ω → ℝ)
    (ib : MemLp B 2 P) (ir : ∀ j, MemLp (R j) 2 P)
    (orth : ∀ j, ∫ x, B x * R j x ∂P = 0)
    (pairs : ∀ j k, j ≠ k → ∫ x, R j x * R k x ∂P = 0) :
    (∫ x, (B x + ∑ j, R j x)^2 ∂P) =
      (∫ x, B x^2 ∂P) + ∑ j, ∫ x, R j x^2 ∂P := by
  classical
  let U := fun x => ∑ j, R j x
  have iu : MemLp U 2 P := memLp_finsetSum univ fun j _ => ir j
  have zero : (∫ x, B x * U x ∂P) = 0 := by
    simp_rw [U,mul_sum]
    erw [integral_finsetSum _ fun j _ => ib.integrable_mul (ir j)]
    exact sum_eq_zero fun j _ => orth j
  have diag : (∫ x, U x^2 ∂P) = ∑ j, ∫ x, R j x^2 ∂P := by
    simp only [U,sq,sum_mul,mul_sum]
    erw [integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (ir k).integrable_mul (ir j)]
    apply sum_congr rfl
    intro j _
    erw [integral_finsetSum _ fun k _ => (ir k).integrable_mul (ir j),sum_eq_single j]
    · rfl
    · exact fun k _ ne => pairs k j ne
    · simp
  have id (x : Ω) : (B x + ∑ j, R j x)^2 = B x^2 + 2*(B x*U x) + U x^2 := by
    unfold U; ring
  simp_rw [id]
  erw [integral_add (ib.integrable_sq.add ((ib.integrable_mul iu).const_mul 2)) iu.integrable_sq,
    integral_add ib.integrable_sq ((ib.integrable_mul iu).const_mul 2),integral_const_mul,
    zero,diag,mul_zero,add_zero]

end
end TopicsSampling.Exposure
