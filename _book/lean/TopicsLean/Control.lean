import TopicsLean.TerzaBase
import TopicsLean.Probit
import TopicsLean.PoissonFE

namespace TopicsLean.Control
open Real Finset MeasureTheory ProbabilityTheory Set
open CausalEconometrics.PoissonIV

/-- Chapter 26. Within a fixed first-stage stratum, assume the
    outcome error has the indicated exponential moment. -/
theorem conditionalMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Ω → ℝ) (η ρ v k : ℝ)
    (control : ∫ i, exp (u i) ∂μ = exp (k+ρ*v)) :
    (∫ i, exp (η+u i) ∂μ) = exp (η+k+ρ*v) := by
  simp_rw [exp_add η]
  rw [integral_const_mul,control,← exp_add,add_assoc]

/-- One sufficient model for the moment restriction. The
    conditional variance has to be absorbed in the fitted index. -/
theorem normalControl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Ω → ℝ) (η ρ v : ℝ) (s : NNReal)
    (law : μ.map u = gaussianReal (ρ*v) s) :
    (∫ i, exp (η+u i) ∂μ) = exp (η+s/2+ρ*v) := by
  apply conditionalMean
  rw [TopicsLean.Probit.normalBaseline u _ _ law,add_comm]

/-- Absorbing first-stage intercepts a and f only reparametrizes
    the two sets of unrestricted second-stage intercepts. -/
theorem absorbed (w z x πz γ a f α δ β θ ρ : ℝ) :
    α+δ+β*w+θ*x+ρ*(w-z*πz-x*γ-a-f) =
      (α-ρ*a)+(δ-ρ*f)+(β+ρ)*w+(θ-ρ*γ)*x-ρ*πz*z := by ring

/-- First-stage slopes also affect the dispersion of the coefficient.
    From the unrestricted coefficients on w and z recover beta. -/
theorem recovery (β ρ πz : ℝ) (hp : πz ≠ 0) :
    (β+ρ)+(-ρ*πz)/πz = β := by field_simp; ring

theorem nullScore (y η v z ρ : ℝ) :
    HasDerivAt (fun t => (v-t*z)*(y-exp (η+ρ*(v-t*z))))
      (-z*(y-exp (η+ρ*v)) + v*ρ*z*exp (η+ρ*v)) 0 := by
  have dv := ((hasDerivAt_id' (0:ℝ)).mul_const z).const_sub v
  convert dv.mul ((((dv.const_mul ρ).const_add η).exp).const_sub y) using 1
  simp
  ring

theorem nullMoment {I : Type*} [Fintype I] (q z y η : I → ℝ)
    (orthogonal : ∑ i, q i*z i*(y i-exp (η i)) = 0) :
    (∑ i, q i*(-z i*(y i-exp (η i)))) = 0 := by
  simp only [neg_mul,mul_neg,← mul_assoc,sum_neg_distrib,orthogonal,neg_zero]

/-- Partial out the same controls in both stages. OLS on w and
    its residual gives the just-identified IV coefficient. -/
theorem linearIV {I : Type*} [Fintype I] (z w y v : I → ℝ)
    (πz β ρ : ℝ) (first : ∀ i, w i = πz*z i+v i)
    (ortho : ∑ i, z i*v i = 0)
    (eW : ∑ i, w i*(y i-β*w i-ρ*v i) = 0)
    (eV : ∑ i, v i*(y i-β*w i-ρ*v i) = 0)
    (relevant : ∑ i, z i*w i ≠ 0) :
    β = (∑ i, z i*y i)/(∑ i, z i*w i) := by
  have hp : πz ≠ 0 := by
    intro h
    simp_rw [first,h,zero_mul,zero_add] at relevant
    contradiction
  have h (i : I) :
      w i*(y i-β*w i-ρ*v i)-v i*(y i-β*w i-ρ*v i) =
        πz*(z i*y i-β*(z i*w i)-ρ*(z i*v i)) := by rw [first]; ring
  have e := sum_congr (show (univ : Finset I) = (univ : Finset I) from rfl) (fun i _ => h i)
  simp only [sum_sub_distrib,← mul_sum,eW,eV,ortho,mul_zero,sub_zero] at e
  rw [eq_div_iff relevant]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hp)).symm

/-- If an identical campaign is sampled m times, profiling each
    copy separately and profiling a common intercept give the same
    optimized criterion. Positive total required. -/
theorem duplicate (A n w : ℝ) (m : ℕ) (hn : 0 < n) (hw : 0 < w) :
    let L := TopicsLean.PoissonFE.logLik A n w
    let M := A - n*log w + (n*log n-n)
    IsGreatest (Set.range (fun c : Fin m → ℝ => ∑ j, L (c j))) (m*M) ∧
    IsGreatest (Set.range (fun c => (m:ℝ)*L c)) (m*M) := by
  intro L M
  have opt : IsGreatest (Set.range L) M := TopicsLean.PoissonFE.profile A n w hn hw
  obtain ⟨c,hc⟩ := opt.1
  constructor
  · refine ⟨⟨fun _ => c, by simp [hc]⟩,?_⟩
    rintro _ ⟨v,rfl⟩
    simpa using sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ => opt.2 (mem_range_self (v j)))
  · refine ⟨⟨c, by simp [hc]⟩,?_⟩
    rintro _ ⟨v,rfl⟩
    exact mul_le_mul_of_nonneg_left (opt.2 (mem_range_self v)) (by positivity)

/-- Signed normal selection integral. For treatment transform the
    latent error e to -e. For controls keep e. -/
theorem shift (a r : ℝ) :
    (∫ x in Iic a, gaussianPDFReal r 1 x) = TopicsLean.Probit.Φ (a-r) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-r)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (-r)) (gaussianPDFReal 0 1) (Iic (a-r))
  have pre : (fun x => x + -r) ⁻¹' Iic (a-r) = Iic a := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Iic]
    constructor <;> intro h₁ <;> linarith
  rw [pre] at h
  simpa only [← sub_eq_add_neg,gaussianPDFReal_sub,zero_add,TopicsLean.Probit.Φ] using h

theorem tilted (a r : ℝ) :
    (∫ x in Iic a, exp (r*x)*gaussianPDFReal 0 1 x) / TopicsLean.Probit.Φ a =
    exp (r^2/2)*(TopicsLean.Probit.Φ (a-r)/TopicsLean.Probit.Φ a) := by
  rw [← shift]
  exact terzaArmIntegral _ _ (standardNormalScore a).2.2

/-- Evaluate E[exp(.4 e + .3 u) | selected arm] for independent
    standard normals. The treated arm uses s=1 and the other s=-1.
    The outer standard Gaussian integral is the independent shock. -/
theorem selection (s η : ℝ) (sign : s=1 ∨ s= -1) :
    let φ := gaussianPDFReal 0 1
    let Φ := TopicsLean.Probit.Φ
    (∫ u, exp (0.3*u) ∂(gaussianReal 0 1)) *
      ((∫ x in Iic (s*η), exp ((-0.4*s)*x)*φ x) / Φ (s*η)) =
    exp 0.125 * (Φ (s*(η+0.4))/Φ (s*η)) := by
  intro φ Φ
  have mg : (∫ u, exp (0.3*u) ∂(gaussianReal 0 1)) = exp 0.045 := by
    have h := mgf_gaussianReal (X:=id) (p:=gaussianReal 0 1)
      (μ:=0) (v:=1) (by simp) (0.3:ℝ)
    norm_num [mgf] at h ⊢
    exact h
  have sqr : (-0.4*s)^2/2 = (0.08:ℝ) := by rcases sign with h|h <;> rw [h] <;> norm_num
  unfold φ Φ
  rw [mg,tilted,← mul_assoc,← exp_add,sqr,
      show (0.045:ℝ)+0.08=0.125 by norm_num,show s*η - -0.4*s = s*(η+0.4) by ring]

theorem remainder (s η : ℝ) (sign : s=1 ∨ s= -1) :
    let Φ := TopicsLean.Probit.Φ
    let m := gaussianPDFReal 0 1 (s*η)/Φ (s*η)
    let R := 0.125 + log (Φ (s*(η+0.4)))-log (Φ (s*η)) - 0.045 - 0.4*s*m
    0 < R ∧ R < 0.08 := by
  intro Φ m R
  have h := terzaNormalRemainder (s*η) (0.4*s) (by rcases sign with h|h <;> rw [h] <;> norm_num)
  have sqr : (0.4*s)^2/2 = (0.08:ℝ) := by rcases sign with h|h <;> rw [h] <;> norm_num
  dsimp only at h
  rw [sqr,show s*η+0.4*s = s*(η+0.4) by ring] at h
  unfold R m Φ TopicsLean.Probit.Φ
  constructor <;> linarith [h.1,h.2]

end TopicsLean.Control
