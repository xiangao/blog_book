module
public import TopicsSampling.OneRestriction

@[expose] public section
open MeasureTheory ProbabilityTheory Module RealInnerProductSpace
open EconometricsGuide.ChowLaw

namespace TopicsSampling.Chow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- x and z are the hours columns, centered within each group and zero
    elsewhere. The difference of the two slopes is a single functional. -/
noncomputable def slopeWeight (x z : E) := (‖x‖^2)⁻¹ • x - (‖z‖^2)⁻¹ • z

theorem asDifference (x z y : E) :
    ⟪slopeWeight x z,y⟫ = ⟪x,y⟫ / ‖x‖^2 - ⟪z,y⟫ / ‖z‖^2 := by
  rw [slopeWeight,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  ring

theorem scale {x z : E} (orth : ⟪x,z⟫ = 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    ‖slopeWeight x z‖^2 = 1/‖x‖^2 + 1/‖z‖^2 := by
  rw [slopeWeight,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    orth,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs]
  have px := norm_ne_zero_iff.mpr hx
  have pz := norm_ne_zero_iff.mpr hz
  field_simp
  ring

theorem identify {x z c : E} (orth : ⟪x,z⟫ = 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (cx : ⟪x,c⟫ = 0) (cz : ⟪z,c⟫ = 0) (a b : ℝ) :
    ⟪slopeWeight x z,c + a • x + b • z⟫ = a-b := by
  have rev : ⟪z,x⟫ = 0 := (real_inner_comm x z).trans orth
  simp only [asDifference,inner_add_right,real_inner_smul_right,cx,cz,orth,rev,
    real_inner_self_eq_norm_sq,zero_div,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]
  ring

variable [FiniteDimensional ℝ E]

/-- For any y the contrast can be read off the unrestricted projection,
    leaving the intercepts and other orthogonal nuisance columns free. -/
theorem readFit (U : Submodule ℝ E) {x z c : E} (ux : x ∈ U) (uz : z ∈ U)
    (orth : ⟪x,z⟫ = 0) (hx : x ≠ 0) (hz : z ≠ 0) (cx : ⟪x,c⟫ = 0) (cz : ⟪z,c⟫ = 0)
    (y : E) (a b : ℝ) (fit : U.starProjection y = c + a • x + b • z) :
    ⟪x,y⟫ / ‖x‖^2 - ⟪z,y⟫ / ‖z‖^2 = a-b := by
  have mem : slopeWeight x z ∈ U := U.sub_mem (U.smul_mem _ ux) (U.smul_mem _ uz)
  have h := (U.mem_orthogonal _).mp (U.sub_starProjection_mem_orthogonal y) _ mem
  rw [inner_sub_right,fit,identify orth hx hz cx cz,asDifference] at h
  exact sub_eq_zero.mp h

/-- Chapter 3, opening test. Under the null only the two slopes must
    agree. The fitted nuisance component c can include distinct intercepts. -/
theorem slopeF [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Submodule ℝ E) {x z c : E} (ux : x ∈ U) (uz : z ∈ U)
    (uc : c ∈ U) (orth : ⟪x,z⟫ = 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (cx : ⟪x,c⟫ = 0) (cz : ⟪z,c⟫ = 0) (a : ℝ)
    (k : finrank ℝ U = 4) (pos : 4 < finrank ℝ E)
    {σ : ℝ} (hs : 0 < σ) (e : Ω → E) (normal : HasLaw e (stdGaussian E) P) :
    let y := fun ω => c + a • x + a • z + σ • e ω
    let d := finrank ℝ E - 4
    HasLaw (fun ω => (⟪x,y ω⟫/‖x‖^2 - ⟪z,y ω⟫/‖z‖^2)^2 /
      ((1/‖x‖^2 + 1/‖z‖^2) * (‖y ω - U.starProjection (y ω)‖^2 / d)))
      (fisherF 1 d) P := by
  intro y d
  have mem : slopeWeight x z ∈ U := U.sub_mem (U.smul_mem _ ux) (U.smul_mem _ uz)
  have pm : 0 < ‖slopeWeight x z‖^2 := by rw [scale orth hx hz]; positivity
  have ne : slopeWeight x z ≠ 0 := by intro h; simp [h] at pm
  have dd : finrank ℝ Uᗮ = d := by
    have hd := U.finrank_add_finrank_orthogonal
    unfold d
    omega
  have null := (identify orth hx hz cx cz a a).trans (sub_self a)
  have mu := U.add_mem (U.add_mem uc (U.smul_mem a ux)) (U.smul_mem a uz)
  have law := exactF P U mem ne mu null dd (Nat.sub_pos_of_lt pos) hs e normal
  simpa only [y,asDifference,scale orth hx hz,div_div_eq_mul_div,div_mul_eq_div_div] using law

end TopicsSampling.Chow
