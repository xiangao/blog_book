import TopicsLean.Panel

namespace TopicsLean.MundlakProjection
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω}

/-- The fitted value in L² is unique even for dependent mean columns.
    Include the constant among X for a projection with intercept. -/
theorem existsFit {K : Type*} [Fintype K] (X : K → Lp ℝ 2 P) (c : Lp ℝ 2 P) :
    let S := Submodule.span ℝ (Set.range X)
    ∃! p : S, ∀ q : S, ‖c-p.val‖ ≤ ‖c-q.val‖ := by
  intro S
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range X)
  let p := S.orthogonalProjection c
  have h := Submodule.orthogonalProjection_minimal (U := S) c
  have best (q : S) : ‖c-p.val‖ ≤ ‖c-q.val‖ := by
    rw [show ‖c-p.val‖ = _ from h]
    exact ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ q
  refine ⟨p,best,?_⟩
  intro q hq
  have qe : ‖c-q.val‖ = ⨅ z : S, ‖c-z.val‖ :=
    (le_antisymm (hq p) (best q)).trans h
  have orth := (S.norm_eq_iInf_iff_real_inner_eq_zero (u := c) q.property).mp qe
  apply Subtype.ext
  have o := orth (p.val-q.val) (S.sub_mem p.property q.property)
  have o' : ⟪c-p.val,p.val-q.val⟫ = 0 :=
    Submodule.orthogonalProjection_inner_eq_zero c _ (S.sub_mem p.property q.property)
  have z : ⟪p.val-q.val,p.val-q.val⟫ = 0 := by
    rw [show p.val-q.val = (c-q.val)-(c-p.val) by abel] at *
    rw [inner_sub_left,o,o',sub_self]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp z)).symm

theorem orthogonal {K : Type*} [Fintype K] (X : K → Lp ℝ 2 P) (c : Lp ℝ 2 P) :
    let S := Submodule.span ℝ (Set.range X)
    letI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range X)
    ∀ j, ⟪c-(S.orthogonalProjection c).val,X j⟫ = 0 := by
  intro S j
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range X)
  exact Submodule.orthogonalProjection_inner_eq_zero c (X j)
    (show X j ∈ S from Submodule.subset_span ⟨j,rfl⟩)

variable [IsProbabilityMeasure P]

/-- Conditioning on the whole history implies orthogonality both
    to the means and to every other integrable test of the history
    for which the product is integrable. -/
theorem test {H : MeasurableSpace Ω} (le : H ≤ M) (c m f : Ω → ℝ)
    (hm : StronglyMeasurable[H] m) (hf : StronglyMeasurable[H] f)
    (ic : Integrable c P) (im : Integrable m P) (prod : Integrable (f*(c-m)) P)
    (model : P[c|H] =ᵐ[P] m) :
    (∫ ω, f ω * (c ω-m ω) ∂P) = 0 := by
  have hz : P[c-m|H] =ᵐ[P] 0 := by
    have h := condExp_sub ic im H
    rw [condExp_of_stronglyMeasurable le hm im] at h
    exact h.trans (model.mono fun ω e => by simp [e])
  change (∫ ω, (f*(c-m)) ω ∂P) = 0
  rw [← integral_condExp (f := f*(c-m)) le]
  have h := (condExp_mul_of_stronglyMeasurable_left hf prod (ic.sub im)).trans
    (Filter.EventuallyEq.rfl.mul hz)
  simpa using integral_congr_ae h

/-- Uniform law on two fair signs. The best affine fit of their
    product on the mean is uniquely zero. Its conditional mean given
    the pair is the product itself, which never vanishes. -/
theorem signs :
    let x : Fin 4 → ℝ := ![-1,-1,1,1]
    let y : Fin 4 → ℝ := ![-1,1,-1,1]
    let c := fun i => x i*y i
    (∀ a b : ℝ, (∑ i, (c i-a-b*((x i+y i)/2))^2)/4 = 1 + a^2 + b^2/2) ∧
    (∀ i, c i ≠ 0) := by
  constructor
  · intro a b
    norm_num [Fin.sum_univ_succ]
    ring
  · simp [Fin.forall_fin_succ]

end TopicsLean.MundlakProjection
