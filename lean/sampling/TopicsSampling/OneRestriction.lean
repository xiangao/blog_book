module
public import TopicsSampling.ChowBase

@[expose] public section
open MeasureTheory ProbabilityTheory Module RealInnerProductSpace
open EconometricsGuide.ChowLaw

namespace TopicsSampling.Chow
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ω]

omit [FiniteDimensional ℝ E] in
/-- The null keeps all design directions except the one representing
    the coefficient contrast. -/
theorem addedSpace {U : Submodule ℝ E} {w : E} (hw : w ∈ U) :
    U ⊓ ((ℝ ∙ w)ᗮ ⊓ U : Submodule ℝ E)ᗮ = ℝ ∙ w := by
  rw [inf_comm]
  exact Submodule.orthogonal_inf_orthogonal_inf_of_le
    ((Submodule.span_singleton_le_iff_mem w U).mpr hw)

theorem extraSS {U : Submodule ℝ E} {w : E} (hw : w ∈ U) (hne : w ≠ 0) (y : E) :
    let R := (ℝ ∙ w)ᗮ ⊓ U
    ‖y-R.starProjection y‖^2 - ‖y-U.starProjection y‖^2 = ⟪w,y⟫^2 / ‖w‖^2 := by
  intro R
  rw [nestedSSRProjection R U inf_le_right]
  refine (congrArg (fun A : Submodule ℝ E => ‖A.starProjection y‖^2) (addedSpace hw)).trans ?_
  rw [Submodule.starProjection_singleton,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  have hp : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  field_simp

/-- One linear restriction in a fixed design. The numerator is the
    squared estimated contrast divided by its variance at unit scale.
    The proof uses Book 1's adapted basis and independent Gaussian blocks. -/
theorem exactF [MeasurableSpace E] [BorelSpace E] (P : Measure Ω)
    (U : Submodule ℝ E) {w μ : E} (hw : w ∈ U) (hne : w ≠ 0)
    (hm : μ ∈ U) (null : ⟪w,μ⟫ = 0)
    {d : ℕ} (dd : finrank ℝ Uᗮ = d) (pos : 0 < d)
    {σ : ℝ} (hs : 0 < σ) (e : Ω → E) (normal : HasLaw e (stdGaussian E) P) :
    let y := fun ω => μ + σ • e ω
    HasLaw (fun ω => (⟪w,y ω⟫^2 / ‖w‖^2) /
        (‖y ω - U.starProjection (y ω)‖^2 / d)) (fisherF 1 d) P := by
  intro y
  let R := (ℝ ∙ w)ᗮ ⊓ U
  have nest : R ≤ U := inf_le_right
  have mu : μ ∈ R := ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr null,hm⟩
  let A := U ⊓ Rᗮ
  have da : finrank ℝ A = 1 := by
    unfold A R
    rw [addedSpace hw,finrank_span_singleton hne]
  let a := stdOrthonormalBasis ℝ R
  let b := (stdOrthonormalBasis ℝ A).reindex (finCongr da)
  let c := (stdOrthonormalBasis ℝ Uᗮ).reindex (finCongr dd)
  have dim : Fintype.card (Fin (finrank ℝ R) ⊕ (Fin 1 ⊕ Fin d)) = finrank ℝ E := by
    have h := Submodule.finrank_add_inf_finrank_orthogonal nest
    rw [inf_comm] at h
    have k := U.finrank_add_finrank_orthogonal
    simp only [Fintype.card_sum,Fintype.card_fin]
    unfold A at da
    omega
  obtain ⟨B,_,first,last⟩ := adaptedBasis R U nest a b c dim
  let sr := fun ω => ‖y ω - R.starProjection (y ω)‖^2
  let su := fun ω => ‖y ω - U.starProjection (y ω)‖^2
  have hsums (ω : Ω) := nullSumsOfSquares R U nest μ (σ • e ω) mu
  have law : HasLaw (fun ω => ((sr ω - su ω)/(↑(1:ℕ):ℝ))/(su ω/d)) (fisherF 1 d) P := by
    apply gaussianChow P _ 1 d one_pos pos B e normal sr su (σ^2) (by positivity)
    · apply Filter.Eventually.of_forall
      intro ω
      rw [show sr ω - su ω = ‖A.starProjection (σ • e ω)‖^2 from (hsums ω).1,
        map_smul,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos hs,projectionSquares A b]
      simp only [B.repr_apply_apply,first]
    · apply Filter.Eventually.of_forall
      intro ω
      rw [show su ω = ‖Uᗮ.starProjection (σ • e ω)‖^2 from (hsums ω).2,
        map_smul,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos hs,projectionSquares Uᗮ c]
      simp only [B.repr_apply_apply,last]
  apply law.congr
  apply Filter.Eventually.of_forall
  intro ω
  have gap : sr ω - su ω = ⟪w,y ω⟫ ^ 2 / ‖w‖^2 := extraSS hw hne (y ω)
  simp only [gap,Nat.cast_one,div_one,su]

end TopicsSampling.Chow
