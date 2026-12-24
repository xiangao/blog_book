import TopicsLean.TobitScore

open MeasureTheory Real Filter ProbabilityTheory Set
open CausalEconometrics.PoissonIV TopicsLean.Probit
open scoped Topology
namespace TopicsLean.Censor
noncomputable section

def φ := gaussianPDFReal 0 1

/-- Use the reflected innovation, so the positive part is m-sX
    on the left tail X ≤ m/s. -/
theorem first (m s : ℝ) (hs : 0 < s) :
    (∫ x in Iic (m/s), (m-s*x)*φ x) = m*Φ (m/s)+s*φ (m/s) := by
  have h := (truncated (-m) s hs).1
  simp only [neg_neg] at h
  have p : 0 < Φ (m/s) := (standardNormalScore _).2.2
  rw [div_eq_iff p.ne'] at h
  have eq : (fun x => (m-s*x)*φ x) = fun x => -((-m+s*x)*φ x) := by
    funext x
    ring
  rw [eq,integral_neg]
  unfold φ
  rw [h]
  field_simp
  ring

theorem second (u : ℝ) :
    (∫ x in Iic u, (u-x)^2*φ x) = (1+u^2)*Φ u+u*φ u := by
  have tail : Tendsto Φ atBot (𝓝 0) := by
    convert tendsto_cdf_atBot (gaussianReal 0 1) using 1
    funext t
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (standardNormalScore t).2.2.le]
    rfl
  have decay (r : ℝ) : Tendsto (fun t : ℝ => |t|^r * φ t) atBot (𝓝 0) := by
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
      (by norm_num : (0:ℝ) < 1/2) r).mono_left atBot_le_cocompact
    convert h.const_mul (Real.sqrt (2*Real.pi))⁻¹ using 1
    · funext t
      simp only [φ,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
      rw [show -(t^2)/2 = -(1/2:ℝ)*t^2 by ring]
      ring
    · ring
  have d : Tendsto φ atBot (𝓝 0) := by simpa using decay 0
  have xd : Tendsto (fun t => t*φ t) atBot (𝓝 0) := by
    have h := (decay 1).neg
    simp only [neg_zero,Real.rpow_one] at h
    apply h.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    simp [abs_of_neg ht]
  have lim : Tendsto (fun x => (1+u^2)*Φ x+(2*u-x)*φ x) atBot (𝓝 0) := by
    simpa [sub_mul] using (tail.const_mul (1+u^2)).add ((d.const_mul (2*u)).sub xd)
  have der := fun x => (truncatedPrimitives φ Φ u u x
    (standardNormalScore x).1 (cdfDerivative x)).2
  have eq := integral_Iic_of_hasDerivAt_of_tendsto' (a:=u) (fun x _ => der x)
    (standardNormalMoments u u).2.integrableOn lim
  simp_rw [sub_sq_comm u]
  rw [eq]
  ring

theorem cross (u : ℝ) :
    (∫ x in Iic u, (-x)*(u-x)*φ x) = Φ u := by
  have h := first u 1 (by norm_num)
  simp only [div_one,one_mul] at h
  have sq : IntegrableOn (fun x => (u-x)^2*φ x) (Iic u) := by
    simp_rw [sub_sq_comm u]
    exact (standardNormalMoments u u).2.integrableOn
  have i : IntegrableOn (fun x => (u-x)*φ x) (Iic u) :=
    (standardNormalMoments u 0).1.integrableOn
  have e (x : ℝ) : (-x)*(u-x)*φ x = (u-x)^2*φ x-u*((u-x)*φ x) := by ring
  simp_rw [e]
  rw [integral_sub sq (Integrable.const_mul i u),integral_const_mul,second,h]
  ring

/-- At a fixed lower cutoff c, the upper-tail conditional mean
    exceeds both c and m. No affine function of m has both properties. -/
def selected (s c m : ℝ) := m+s*mills ((m-c)/s)

theorem upper (s c m : ℝ) (hs : 0 < s) :
    c+(∫ x in Iic ((m-c)/s), (m-c-s*x)*φ x)/Φ ((m-c)/s) = selected s c m ∧
    c < selected s c m ∧ m < selected s c m := by
  have d : 0 < φ ((m-c)/s) := (standardNormalScore _).2.1
  have p : 0 < Φ ((m-c)/s) := (standardNormalScore _).2.2
  have g := (truncated (c-m) s hs).2
  rw [neg_sub] at g
  rw [first _ _ hs]
  change c+_ = m+s*(φ _/Φ _) ∧ c < m+s*(φ _/Φ _) ∧ m < m+s*(φ _/Φ _)
  refine ⟨?_,?_,lt_add_of_pos_right _ (mul_pos hs (div_pos d p))⟩
  · field_simp
    ring
  · unfold φ
    linarith

theorem nonlinear (s c a b : ℝ) (hs : 0 < s) :
    ¬∀ m, selected s c m = a+b*m := by
  intro h
  have l (m) := (upper s c m hs).2
  by_cases e : b = 0
  · have t := (l a).2
    rw [h,e] at t
    linarith
  have t := (l ((c-a)/b)).1
  rw [h,mul_div_cancel₀ _ e] at t
  linarith

/-- Population OLS in the simulation. By Gaussian conditioning, after
    centering the two controls, Cov(T,Z₁)=2p, Cov(T,Z₂)=5p/2,
    Cov(T,η)=3p/2. Use the three normal equations in deviations from
    the structural coefficients. -/
theorem raw (v p b a c : ℝ) (hp : 0 < p) (rank : 7*p^2 < v)
    (t : v*(b-2)+2*p*(a-1/2)+5/2*p*(c-1/2) = 3*p)
    (x : 2*p*(b-2) + (a-1/2) + (c-1/2)/2 = 0)
    (z : 5/2*p*(b-2) + (a-1/2)/2 + (c-1/2) = 0) :
    b = 2+3*p/(v-7*p^2) ∧ 2 < b := by
  have d := sub_pos.mpr rank
  have e : b-2 = 3*p/(v-7*p^2) := by
    rw [eq_div_iff d.ne']
    linear_combination t - p*x - 2*p*z
  exact ⟨by linarith,sub_pos.mp ((div_pos (by positivity : 0 < 3*p) d).trans_eq e.symm)⟩

end
end TopicsLean.Censor
