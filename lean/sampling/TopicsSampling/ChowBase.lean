module
public import TopicsSampling.ScoreBase
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

-- Book 1 extracts, adapted for module export.
-- Wald.lean lines 10–17, SHA256 0c77478c35d6a74e32bdef708f3a4427b2890ab824c709071a4421539e831235
-- ChowLaw.lean lines 4–58 and 101–189, SHA256 73172c9dab76d2744a1a60ba2693ef00d5a74913c7d4b01741be56b7fd23d082
@[expose] public section
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.Wald

/-- Chi-square with q degrees of freedom, defined by independent N(0,1) draws. -/
noncomputable def chiSquare (q : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin q => gaussianReal 0 1).map (fun x => ∑ i, (x i)^2)

instance (q : ℕ) : IsProbabilityMeasure (chiSquare q) :=
  ⟨by rw [chiSquare, Measure.map_apply_of_aemeasurable (show Measurable (fun x : Fin q → ℝ => ∑ i, (x i)^2) from by fun_prop).aemeasurable MeasurableSet.univ]; simp⟩
end EconometricsGuide.Wald
open MeasureTheory ProbabilityTheory
namespace EconometricsGuide.ChowLaw
open EconometricsGuide.Wald

/-- Ratio of independent chi-square variables divided by their degrees of freedom. -/
noncomputable def fisherF (q d : ℕ) : Measure ℝ :=
  ((chiSquare q).prod (chiSquare d)).map (fun x : ℝ × ℝ => (x.1/q)/(x.2/d))

private theorem squares (q : ℕ) : MeasurePreserving (fun x : Fin q → ℝ => ∑ i, (x i)^2)
    (Measure.pi fun _ => gaussianReal 0 1) (chiSquare q) := ⟨by fun_prop, rfl⟩

/-- The common fitted directions are discarded. The contrast and residual
directions are independent Gaussian blocks, giving the exact F law. -/
theorem coordinateF (k q d : ℕ) (_hq : 0 < q) (_hd : 0 < d) :
    HasLaw (fun x : (Fin k ⊕ (Fin q ⊕ Fin d)) → ℝ =>
      ((∑ i, (x (.inr (.inl i)))^2)/q) / ((∑ j, (x (.inr (.inr j)))^2)/d))
      (fisherF q d) (Measure.pi fun _ => gaussianReal 0 1) := by
  have split := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin k ⊕ (Fin q ⊕ Fin d) => gaussianReal 0 1)
  have block := measurePreserving_sumPiEquivProdPi (fun _ : Fin q ⊕ Fin d => gaussianReal 0 1)
  have sqs := (squares q).prod (squares d)
  have ratio : MeasurePreserving (fun x : ℝ × ℝ => (x.1/q)/(x.2/d))
      ((chiSquare q).prod (chiSquare d)) (fisherF q d) := ⟨by fun_prop, rfl⟩
  exact (ratio.comp (sqs.comp (block.comp (measurePreserving_snd.comp split)))).hasLaw

/-- Finite-sample test for any orthonormal regression basis whose three
blocks span the pooled fit, the added fit and the unrestricted residual.
The error is standardized by its common standard deviation. -/
theorem gaussianChow {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) (k q d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (b : OrthonormalBasis (Fin k ⊕ (Fin q ⊕ Fin d)) ℝ E)
    (e : Ω → E) (normal : HasLaw e (stdGaussian E) P)
    (restricted unrestricted : Ω → ℝ) (v : ℝ) (hv : 0 < v)
    (added : ∀ᵐ ω ∂P, restricted ω - unrestricted ω =
      v * ∑ i, (b.repr (e ω) (.inr (.inl i)))^2)
    (resid : ∀ᵐ ω ∂P, unrestricted ω = v * ∑ j, (b.repr (e ω) (.inr (.inr j)))^2) :
    HasLaw (fun ω => ((restricted ω - unrestricted ω)/q)/(unrestricted ω/d)) (fisherF q d) P := by
  have coords : HasLaw (fun x : E => (b.repr x).ofLp) (Measure.pi fun _ => gaussianReal 0 1)
      (stdGaussian E) := by
    refine ⟨by fun_prop, ?_⟩
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map (by fun_prop) (by fun_prop)]
    convert Measure.map_id using 2
    funext w i
    classical
    rcases i with i | (i | i) <;> simp [Pi.single_apply, b.repr_self]
  have law := (coordinateF k q d hq hd).comp (coords.comp normal)
  apply law.congr
  filter_upwards [added, resid] with ω ha hr
  dsimp [Function.comp_def]
  rw [ha, hr]
  field_simp [hv.ne']

open Matrix Module
open scoped Matrix
/-- The gain in SSR for nested least-squares fits is the squared projection
onto the added directions, for every response vector. -/
theorem nestedSSRProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R U : Submodule ℝ E) (nest : R ≤ U) (y : E) :
    ‖y - R.starProjection y‖^2 - ‖y - U.starProjection y‖^2 =
      ‖(U ⊓ Rᗮ : Submodule ℝ E).starProjection y‖^2 := by
  let a := U.starProjection y - R.starProjection y
  have ra := R.sub_starProjection_mem_orthogonal y
  have ua := U.sub_starProjection_mem_orthogonal y
  have am : a ∈ U ⊓ Rᗮ := by
    refine ⟨U.sub_mem (U.starProjection_apply_mem y) (nest (R.starProjection_apply_mem y)), ?_⟩
    have h := Rᗮ.sub_mem ra (Submodule.orthogonal_le nest ua)
    change a ∈ Rᗮ
    rwa [show a = (y - R.starProjection y) - (y - U.starProjection y) by dsimp [a]; abel]
  have proj : (U ⊓ Rᗮ : Submodule ℝ E).starProjection y = a := by
    apply Submodule.eq_starProjection_of_mem_orthogonal am
    have h₁ : y - U.starProjection y ∈ (U ⊓ Rᗮ : Submodule ℝ E)ᗮ :=
      Submodule.orthogonal_le inf_le_left ua
    have h₂ : R.starProjection y ∈ (U ⊓ Rᗮ : Submodule ℝ E)ᗮ :=
      Submodule.orthogonal_le inf_le_right (R.le_orthogonal_orthogonal (R.starProjection_apply_mem y))
    convert (U ⊓ Rᗮ : Submodule ℝ E)ᗮ.add_mem h₁ h₂ using 1; dsimp [a]; abel
  have py := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a (y-U.starProjection y)
    ((U.mem_orthogonal _).1 ua _ am.1)
  have eqn : a + (y-U.starProjection y) = y-R.starProjection y := by dsimp [a]; abel
  rw [eqn] at py
  rw [proj]
  nlinarith only [py]

/-- Under a common conditional mean in the restricted design, both Chow
sums of squares come entirely from orthogonal components of the error. -/
theorem nullSumsOfSquares {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R U : Submodule ℝ E) (nest : R ≤ U) (μ e : E) (hμ : μ ∈ R) :
    let y := μ + e
    (‖y-R.starProjection y‖^2 - ‖y-U.starProjection y‖^2 =
      ‖(U ⊓ Rᗮ : Submodule ℝ E).starProjection e‖^2) ∧
      ‖y-U.starProjection y‖^2 = ‖Uᗮ.starProjection e‖^2 := by
  have r : R.starProjection μ = μ := R.starProjection_mem_subspace_eq_self ⟨μ,hμ⟩
  have u : U.starProjection μ = μ := U.starProjection_mem_subspace_eq_self ⟨μ,nest hμ⟩
  dsimp only
  simp only [map_add, r, u, add_sub_add_left_eq_sub]
  exact ⟨nestedSSRProjection R U nest e, by rw [Submodule.starProjection_orthogonal_val]⟩

open RealInnerProductSpace

private theorem orthonormalJoin {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : I → E} {b : J → E} (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b)
    (orth : ∀ i j, ⟪a i,b j⟫ = 0) : Orthonormal ℝ (Sum.elim a b) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using orthonormal_iff_ite.mp ha i j
  · simp [orth]
  · simpa using (real_inner_comm (a j) (b i)).trans (orth j i)
  · simpa using orthonormal_iff_ite.mp hb i j

/-- Join orthonormal bases of the pooled, contrast and residual spaces
into a single sample basis while preserving all three sets of vectors. -/
theorem adaptedBasis {E I J K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [Fintype J] [Fintype K]
    (R U : Submodule ℝ E) (nest : R ≤ U)
    (a : OrthonormalBasis I ℝ R) (b : OrthonormalBasis J ℝ (U ⊓ Rᗮ : Submodule ℝ E))
    (c : OrthonormalBasis K ℝ Uᗮ)
    (dim : Fintype.card (I ⊕ (J ⊕ K)) = finrank ℝ E) :
    ∃ B : OrthonormalBasis (I ⊕ (J ⊕ K)) ℝ E,
      (∀ i, B (.inl i) = a i) ∧ (∀ j, B (.inr (.inl j)) = b j) ∧
      (∀ k, B (.inr (.inr k)) = c k) := by
  let A := fun i => (a i : E)
  let V := fun j => (b j : E)
  let W := fun k => (c k : E)
  have hv : Orthonormal ℝ (Sum.elim A (Sum.elim V W)) := by
    apply orthonormalJoin (R.subtypeₗᵢ.orthonormal_comp_iff.mpr a.orthonormal)
    · apply orthonormalJoin ((U ⊓ Rᗮ : Submodule ℝ E).subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal)
        (Uᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr c.orthonormal)
      exact fun j k => (U.mem_orthogonal _).1 (c k).property _ (b j).property.1
    · intro i jk
      cases jk with
      | inl j => exact (R.mem_orthogonal _).1 (b j).property.2 _ (a i).property
      | inr k => exact (U.mem_orthogonal _).1 (c k).property _ (nest (a i).property)
  let B := OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank' dim).ge
  exact ⟨B, by simp [B,A], by simp [B,V], by simp [B,W]⟩

theorem projectionSquares {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] (V : Submodule ℝ E) (b : OrthonormalBasis I ℝ V) (e : E) :
    ‖V.starProjection e‖^2 = ∑ i, ⟪(b i : E),e⟫^2 := by
  change ‖V.orthogonalProjectionOnto e‖^2 = _
  have h := EuclideanSpace.real_norm_sq_eq (b.repr (V.orthogonalProjectionOnto e))
  simpa only [LinearIsometryEquiv.norm_map, b.repr_apply_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using h
end EconometricsGuide.ChowLaw
