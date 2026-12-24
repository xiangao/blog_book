module
public import TopicsSampling.TiltGradient

@[expose] public section
open MeasureTheory Filter
namespace TopicsSampling.Tilt

variable {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : MeasurableSpace Ω}

/-- Integrate a conditional second moment against a nonnegative
    weight. Apply first given (A,X) and then given X. -/
theorem weighted (g : G ≤ M) (W U : Ω → ℝ)
    (mw : StronglyMeasurable[G] W) (iw : Integrable W P) (p : 0 ≤ᵐ[P] W)
    (iu : Integrable U P) (j : Integrable (W*U) P)
    {a b : ℝ} (bounds : ∀ᵐ x ∂P, a ≤ P[U | G] x ∧ P[U | G] x ≤ b) :
    a*(∫ x, W x ∂P) ≤ (∫ x, W x*U x ∂P) ∧
      (∫ x, W x*U x ∂P) ≤ b*(∫ x, W x ∂P) := by
  have e := condExp_mul_of_stronglyMeasurable_left mw j iu
  have eq := (integral_congr_ae e.symm).trans (integral_condExp g)
  change (∫ x, W x * P[U | G] x ∂P) = (∫ x, W x * U x ∂P) at eq
  have k : Integrable (fun x => W x*P[U | G] x) P := integrable_condExp.congr e
  rw [← eq,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae (iw.const_mul _) k
    filter_upwards [p,bounds] with x hx bnd
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left bnd.1 hx
  · apply integral_mono_ae k (iw.const_mul _)
    filter_upwards [p,bounds] with x hx bnd
    rw [mul_comm b]; exact mul_le_mul_of_nonneg_left bnd.2 hx

/-- R is W(Y-m), T is the centered tilted mean. -/
theorem decomposition (g : G ≤ M) (R T : Ω → ℝ)
    (m : StronglyMeasurable[G] T) (z : P[R | G] =ᵐ[P] 0)
    (i : Integrable R P) (iR : Integrable (fun x => R x ^ 2) P)
    (iT : Integrable (fun x => T x ^ 2) P) (j : Integrable (T*R) P) :
    (∫ x, (R x+T x)^2 ∂P) = (∫ x, R x^2 ∂P) + ∫ x, T x^2 ∂P := by
  have e := condExp_mul_of_stronglyMeasurable_left m j i
  have h : (∫ x, (T*R) x ∂P) = 0 := by
    rw [← integral_condExp (f:=T*R) g,integral_congr_ae e,
      integral_congr_ae (EventuallyEq.rfl.mul z),mul_zero]
    simp
  have eq (x : Ω) : (R x + T x)^2 = R x^2 + T x^2 + 2*(T*R) x := by
    simp only [Pi.mul_apply]; ring
  simp_rw [eq]
  erw [integral_add (iR.add iT) (j.const_mul _),integral_add iR iT,integral_const_mul,
    h,mul_zero,add_zero]

theorem spread (U : Ω → ℝ) {a b : ℝ} (i : Integrable U P)
    (e : ∀ᵐ x ∂P, a ≤ P[U | G] x ∧ P[U | G] x ≤ b) (g : G ≤ M) :
    a ≤ (∫ x, U x ∂P) ∧ (∫ x, U x ∂P) ≤ b := by
  simpa using weighted (P:=P) (M:=M) g 1 U stronglyMeasurable_const
    (integrable_const _) (ae_of_all _ fun _ => zero_le_one) i (by simpa using i) e

/-- Transfer the density-ratio bounds to the gradient. S is the
    expected square of the ratio and R the residual second moment. -/
theorem varianceOrder {a b d c C B R S T : ℝ} (hd : 1 ≤ d) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (p : a*d ≤ S) (q : S ≤ b*d)
    (l : c*S ≤ R) (u : R ≤ C*S) (t : 0 ≤ T) (m : T ≤ B) :
    c*a*d ≤ R+T ∧ R+T ≤ (C*b+B)*d := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left p hc]
  · nlinarith [mul_le_mul_of_nonneg_left q hC]

/-- Compare a fitted score with the oracle. The multiplier r is
    Z / Zhat. The same history-specific envelope e bounds |r-1|
    and the error of the tilted mean, up to a common constant. -/
theorem scoreError {r w y m u e B : ℝ} (p : 0 ≤ w)
    (a : |r-1| ≤ e) (b : |u-m| ≤ e) (c : |y-m| ≤ B) (h : |r| ≤ B) :
    (r*w*(y-u)+u-(w*(y-m)+m))^2 ≤ (8*B^2*w^2+2)*e^2 := by
  have eq : r*w*(y-u)+u-(w*(y-m)+m) = w*((r-1)*(y-m)-r*(u-m))+(u-m) := by ring
  have g : |(r-1)*(y-m)-r*(u-m)| ≤ 2*B*e := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul a c (abs_nonneg _) ((abs_nonneg _).trans a),
      mul_le_mul h b (abs_nonneg _) ((abs_nonneg _).trans h)]
  have d := pow_le_pow_left₀ (mul_nonneg p (abs_nonneg _)) (mul_le_mul_of_nonneg_left g p) 2
  rw [mul_pow,sq_abs] at d
  have f := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at f
  rw [eq]
  nlinarith only [d,f,sq_nonneg (w*((r-1)*(y-m)-r*(u-m))-(u-m))]

end TopicsSampling.Tilt
