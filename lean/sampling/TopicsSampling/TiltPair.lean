module
public import TopicsSampling.TiltTesting
public import TopicsSampling.TiltEdge

@[expose] public section
open MeasureTheory Set Real Filter
open scoped ENNReal

namespace TopicsSampling.Tilt

/-- Distance below the upper endpoint is uniform. Under the null
    the outcome is an independent fair sign. -/
noncomputable def unitLaw := (volume : Measure ℝ).restrict (Ioc 0 1)
noncomputable def fair : Measure Bool :=
  (2:ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
noncomputable def base := unitLaw.prod fair
def sign (y : Bool) : ℝ := if y then 1 else -1

instance unitProb : IsProbabilityMeasure unitLaw := by
  constructor; simp [unitLaw]
instance fairProb : IsProbabilityMeasure fair := by
  constructor; norm_num [fair,← one_add_one_eq_two]
  rw [← one_add_one_eq_two]
  simpa [mul_add] using ENNReal.inv_mul_cancel (by norm_num : (1+1:ℝ≥0∞) ≠ 0) (by norm_num)
instance baseProb : IsProbabilityMeasure base := by
  unfold base; infer_instance

theorem signMean : (∫ y, sign y ∂fair) = 0 := by
  rw [fair,integral_smul_measure,integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp))]
  simp [sign]

theorem signSquare (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

noncomputable def unifW (d x : ℝ) := lap d x / mass (fun _ => 1) 1 d
noncomputable def energy (d : ℝ) := ∫ x, (unifW d x)^2 ∂unitLaw

theorem unifMass {d : ℝ} (hd : 0 < d) :
    mass (fun _ => 1) 1 d = (1-exp (-d))/d := by
  simpa [mass] using area hd (show (0:ℝ) ≤ 1 by norm_num)

theorem uniformBounds {d : ℝ} (hd : 1 ≤ d) :
    1/(2*d) ≤ mass (fun _ => 1) 1 d ∧ mass (fun _ => 1) 1 d ≤ 1/d := by
  have h : 1 ≤ d*1 := by linarith
  exact edges (fun _ => 1) (by linarith) zero_lt_one le_rfl h zero_lt_one zero_lt_one
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (by simpa using lapInt 1 d)

theorem size {d : ℝ} (hd : 1 ≤ d) (x : ℝ) (hx : 0 ≤ x) : 0 < unifW d x ∧ unifW d x ≤ 2*d := by
  have h := (uniformBounds hd).1
  have pd : 0 < d := by linarith
  have b : 0 < mass (fun _ => 1) 1 d := lt_of_lt_of_le (by positivity) h
  have a : lap d x ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)
  exact ⟨div_pos (exp_pos _) b, (div_le_iff₀ b).mpr
    (a.trans (by rw [mul_comm]; exact (div_le_iff₀ (by positivity : 0 < 2*d)).mp h))⟩

theorem unifEnergy {d : ℝ} (hd : 1 ≤ d) : d/4 ≤ energy d ∧ energy d ≤ 2*d := by
  obtain ⟨l,u⟩ := uniformBounds hd
  obtain ⟨a,b⟩ := uniformBounds (show 1 ≤ 2*d by linarith)
  have eq : energy d = mass (fun _ => 1) 1 (2*d)/(mass (fun _ => 1) 1 d)^2 := by
    simpa [energy,unifW,unitLaw] using second (fun _ => 1) 1 d
  rw [eq]
  simpa using growth (by linarith : 0 < d) zero_lt_one zero_lt_one l u a b

/-- Shift the conditional sign mean by e times the normalized weight.
    This multiplies the null density by 1+e*w*Y. -/
noncomputable def multiplier (d e : ℝ) (z : ℝ × Bool) :=
  1+e*(unifW d z.1*sign z.2)

theorem binaryModel (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1/2) :
    let p := (1+t)/2
    0 < p ∧ p < 1 ∧ p-(1-p) = t ∧
    3/4 ≤ p*(1-t)^2+(1-p)*(-1-t)^2 := by
  dsimp
  refine ⟨by linarith,by linarith,by ring,?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1/2+t by linarith)]

theorem positive {d e : ℝ} (hd : 1 ≤ d) (he : 0 ≤ e) (small : e*(2*d) ≤ 1/2) :
    0 ≤ᵐ[base] multiplier d e := by
  have h : ∀ᵐ x ∂unitLaw, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  have b := size hd z.1 hz.1.le
  change 0 ≤ 1 + e*(unifW d z.1*sign z.2)
  cases hsign : z.2 <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;>
    nlinarith [mul_le_mul_of_nonneg_left b.2 he]

noncomputable def direction (d : ℝ) (z : ℝ × Bool) := unifW d z.1*sign z.2

theorem centered (d : ℝ) : (∫ z, direction d z ∂base) = 0 := by
  unfold direction base
  rw [integral_prod_mul (unifW d) sign,signMean,mul_zero]

theorem signal (d : ℝ) :
    Integrable (direction d) base ∧ Integrable (fun z => direction d z ^ 2) base ∧
    (∫ z, direction d z ^ 2 ∂base) = energy d := by
  have w : Continuous (unifW d) := by unfold unifW lap; fun_prop
  have i : Integrable (unifW d) unitLaw := w.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have j : Integrable (fun x => (unifW d x)^2) unitLaw :=
    (w.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have s : Integrable sign fair := Integrable.of_finite
  refine ⟨i.mul_prod s,?_,?_⟩
  · simp only [direction,mul_pow,signSquare,mul_one]
    exact j.comp_fst _
  · simp_rw [direction,mul_pow,signSquare]
    rw [base,integral_prod_mul (fun x => unifW d x ^ 2) (fun _ => (1:ℝ))]
    rw [integral_const,probReal_univ,one_smul,mul_one]; rfl

theorem alternative (d e : ℝ) :
    (∫ x, multiplier d e x ∂base) = 1 ∧
    Integrable (fun x => (multiplier d e x)^2) base ∧
    (∫ x, (multiplier d e x)^2 ∂base) = 1+e^2*energy d ∧
    (∫ x, multiplier d e x * direction d x ∂base) = e*energy d := by
  obtain ⟨i,j,z⟩ := signal d
  have eq : multiplier d e = fun x => 1+e*direction d x := rfl
  have sq : (fun x => (multiplier d e x)^2) =
      fun x => (1+2*e*direction d x)+e^2*(direction d x)^2 := by
    funext x; rw [eq]; ring
  have k := (integrable_const (μ:=base) (1:ℝ)).add (i.const_mul (2*e))
  have prod : (fun x => multiplier d e x * direction d x) =
      fun x => direction d x + e*(direction d x)^2 := by
    funext x; rw [eq]; ring
  rw [sq,prod,eq]
  refine ⟨?_,k.add (j.const_mul _),?_,?_⟩
  · rw [integral_add (integrable_const _) (i.const_mul e),integral_const_mul,centered]
    simp
  · erw [integral_add k (j.const_mul (e^2)),integral_add (integrable_const _) (i.const_mul (2*e)),
      integral_const_mul,integral_const_mul,z,centered]
    simp
  · rw [integral_add i (j.const_mul e),integral_const_mul,z,centered,zero_add]

/-- Two-point minimax lower bound for absolute risk. The high-dose
    end is x=0 in distance coordinates. The outcome is ±1. In the
    second law the sign has conditional mean r*w/(4*d). Its likelihood
    relative to the null is a product over n independent draws.
    Choose r = min(1,sqrt(d/n)). Both conditional variances are ≥ 3/4.
    The risks are assumed finite. -/
theorem lower {n : ℕ} {d r : ℝ} (hd : 1 ≤ d)
    (hr : 0 ≤ r) (hu : r ≤ 1) (hs : n*r^2 ≤ d)
    (T : (Fin n → ℝ × Bool) → ℝ)
    (i : Integrable (fun x => |T x|) (iid base n))
    (j : Integrable (fun x => likelihood (multiplier d (r/(4*d))) x *
      |T x-r/(4*d)*energy d|) (iid base n)) :
    r/64 ≤ max (∫ x, |T x| ∂iid base n)
      (∫ x, likelihood (multiplier d (r/(4*d))) x * |T x-r/(4*d)*energy d| ∂iid base n) := by
  let e := r/(4*d)
  have pd : 0 < d := by linarith
  have pe : 0 ≤ e := by unfold e; positivity
  have a : 0 ≤ energy d := (by linarith [(unifEnergy hd).1])
  have c : e*(2*d) ≤ 1/2 := by unfold e; field_simp; linarith
  have b : n*(e^2*energy d) ≤ 1/2 := by
    calc
      _ ≤ n*(e^2*(2*d)) := by gcongr; exact (unifEnergy hd).2
      _ = n*r^2/(8*d) := by unfold e; field_simp; ring
      _ ≤ 1/2 := by field_simp; linarith
  obtain ⟨m,f,g,_⟩ := alternative d e
  obtain ⟨pos,mass1,sq,small⟩ := experiment _ n (e^2*energy d)
    (by positivity) b (positive hd pe c) m f g
  have k := pairRisk (iid base n) _ T 0 (e*energy d) pos mass1 sq small (by simpa) j
  simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg pe a)] at k
  refine le_trans ?_ k
  have goal := mul_le_mul_of_nonneg_left (unifEnergy hd).1 pe
  have eq : e*(d/4) = r/16 := by unfold e; field_simp; ring
  linarith

theorem chooseScale {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 1 ≤ d) :
    let r := min 1 (√(d/n))
    0 ≤ r ∧ r ≤ 1 ∧ n*r^2 ≤ d := by
  intro r
  have pd : 0 < d := by linarith
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pr : 0 ≤ r := le_min zero_le_one (sqrt_nonneg _)
  refine ⟨pr,min_le_left _ _,?_⟩
  calc
    _ ≤ n*(√(d/n))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ pr (min_le_right _ _) 2) pn.le
    _ = d := by rw [sq_sqrt (by positivity)]; field_simp

end TopicsSampling.Tilt
