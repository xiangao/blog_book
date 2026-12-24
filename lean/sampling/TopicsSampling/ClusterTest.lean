module
public import TopicsSampling.Sandwich
public import TopicsSampling.Student
public import TopicsSampling.ChowBase

@[expose] public section
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.LinearScore

theorem factors (N : ℕ → ℕ) (h : ∀ n, n ≤ N n) (k : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)/(n-1)*(((N n:ℝ)-1)/(N n-k))) atTop (𝓝 1) := by
  have hn : Tendsto N atTop atTop := tendsto_atTop_mono h tendsto_id
  have a := (Ratio.adjustment k).comp hn
  have l := (Ratio.adjustment 1).comp hn
  have f := (Ratio.adjustment 1).mul (a.div l one_ne_zero)
  rw [div_one,mul_one] at f
  apply f.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hn'
  dsimp
  rw [div_div_div_cancel_left₀ _ _ (by positivity : (N n:ℝ) ≠ 0)]

theorem squareLaw : HasLaw (fun z : ℝ => z^2)
    (EconometricsGuide.Wald.chiSquare 1) (gaussianReal 0 1) := by
  have m := measurePreserving_eval (α := fun _ : Fin 1 => ℝ)
    (fun _ => gaussianReal 0 1) 0
  refine ⟨by fun_prop,?_⟩
  rw [← m.map_eq,Measure.map_map (by fun_prop) m.measurable]
  simp [EconometricsGuide.Wald.chiSquare,Function.comp_def,Function.eval]

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
set_option maxHeartbeats 1000000
variable {X : ℕ → Ω → Row (EuclideanSpace ℝ ι)} {J : ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι))ˣ} {b : (EuclideanSpace ℝ ι)} {S : Matrix ι ι ℝ}

theorem projection (reg : Regular P X b J) (psd : S.PosSemidef)
    (cov : ∀ t : (EuclideanSpace ℝ ι), Var[fun ω => ⟪score b (X 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (W : (EuclideanSpace ℝ ι) →L[ℝ] ℝ) :
    HasLaw (fun z => W z) (gaussianReal 0 (∫ ω, (W (score b (X 0 ω)))^2 ∂P).toNNReal)
      (multivariateGaussian 0 S) := by
  let Q := multivariateGaussian (0 : (EuclideanSpace ℝ ι)) S
  let t := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm W
  have tv (w : (EuclideanSpace ℝ ι)) : ⟪t,w⟫ = W w := InnerProductSpace.toDual_symm_apply
  have gauss := IsGaussian.map_eq_gaussianReal (μ := Q) (innerSL ℝ t)
  have mean : ∫ z, (innerSL ℝ t) z ∂Q = 0 := by
    rw [(innerSL ℝ t).integral_comp_id_comm IsGaussian.integrable_id]
    simp [Q]
  have v : Var[⇑(innerSL ℝ t); Q] = ∫ ω, (W (score b (X 0 ω)))^2 ∂P := by
    change Var[fun z => ⟪t,z⟫; Q] = _
    rw [← covariance_self, ← covarianceBilin_apply_eq_cov,
      covarianceBilin_multivariateGaussian psd,← cov]
    · have eq : (fun ω => ⟪score b (X 0 ω),t⟫) = (fun x => W ((score b ∘ X 0) x)) := by
        funext ω
        rw [real_inner_comm,tv]
        rfl
      rw [eq,variance_eq_sub (reg.moment.continuousLinearMap_comp W)]
      have m := W.integral_comp_comm (reg.moment.integrable (by norm_num))
      simp only [Function.comp_apply,reg.zero,map_zero] at m
      simp [m]
    · exact IsGaussian.memLp_two_id
    · fun_prop
  rw [mean,v] at gauss
  refine ⟨by fun_prop,?_⟩
  rw [show (fun z => W z) = ⇑(innerSL ℝ t) from funext fun w => (tv w).symm]
  exact gauss

theorem contrast (reg : Regular P X b J) (psd : S.PosSemidef)
    (cov : ∀ t : (EuclideanSpace ℝ ι), Var[fun ω => ⟪score b (X 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (D : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (D (fit X n ω) - D b))
      atTop (fun z => D.comp J.inv z) (fun _ => P) (multivariateGaussian 0 S) := by
  have ms : Measurable (score b) := by unfold score; fun_prop
  have clt := EconometricsGuide.ScoreCLT.iidScore P (fun i => score b ∘ X i)
    reg.moment reg.zero (reg.independent.comp _ (fun _ => ms))
    (fun i => (reg.identical i).comp ms) S psd cov
  have lim := tendstoInMeasure_of_tendsto_ae
    (fun n => (weightMeas reg D n).aestronglyMeasurable) ((limits reg D).mono fun _ h => h.2.2)
  have j := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : (EuclideanSpace ℝ ι) × ((EuclideanSpace ℝ ι) →L[ℝ] ℝ) => z.2 z.1) (by fun_prop) lim (weightMeas reg D)
  refine Ratio.transfer j (fun n => AEMeasurable.const_mul
    ((D.measurable.comp_aemeasurable (fitMeas reg n)).sub aemeasurable_const) _) ?_
  filter_upwards [limits reg D] with ω hω
  filter_upwards [hω.1] with n hn
  exact scaled X b D n ω hn

/-- One restriction. Each iid unit includes all its rows from both equations.
    The limit allows arbitrary dependence within that unit. -/
theorem wald (reg : Regular P X b J) (psd : S.PosSemidef)
    (cov : ∀ t : (EuclideanSpace ℝ ι), Var[fun ω => ⟪score b (X 0 ω),t⟫; P] = t ⬝ᵥ S *ᵥ t)
    (D : EuclideanSpace ℝ ι →L[ℝ] ℝ) {k : ℕ → Ω → ℝ} (mk : ∀ n, AEMeasurable (k n) P)
    (ck : ∀ᵐ ω ∂P, Tendsto (fun n => k n ω) atTop (𝓝 1))
    (pos : 0 < ∫ ω, (D.comp J.inv (score b (X 0 ω)))^2 ∂P) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n * (D (fit X n ω) - D b) /
      Real.sqrt (k n ω * sandwich D X n ω))^2)
      atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare 1) := by
  have h := Ratio.student (V := fun n ω => k n ω * sandwich D X n ω)
    (contrast reg psd cov D) (projection reg psd cov (D.comp J.inv))
    (fun n => (mk n).mul (sandwichMeas reg D n)) (by
      filter_upwards [ck,consistent reg D] with ω hk hs
      simpa using hk.mul hs) pos
  exact Ratio.changeLaw (h.continuous_comp (g := fun z => z^2) (by fun_prop)) squareLaw

end TopicsSampling.LinearScore
