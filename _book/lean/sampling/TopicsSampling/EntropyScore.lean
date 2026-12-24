module
public import TopicsSampling.EntropyLaw

@[expose] public section
open Real Finset MeasureTheory ProbabilityTheory
namespace TopicsSampling.Entropy
open OverlapLimit

variable {G : Type*} [Fintype G] [Nonempty G]

/-- Derivative of the observed-data ATT at r with outcome totals r*m.
    H and K are perturbations of joint masses and outcome totals. -/
noncomputable def derivative (r m H K : Mass G) :=
  (∑ j, (K j true - (m j false + target r m)*H j true -
     (r j true/r j false)*(K j false - m j false*H j false))) / share r

noncomputable def functional (r W : Mass G) :=
  (∑ j, (W j true - r j true * (W j false / r j false))) / share r

theorem sharePos {r : Mass G} (pos : Positive r) : 0 < share r :=
  sum_pos (fun j _ => pos j true) univ_nonempty

theorem path {r : Mass G} (pos : Positive r) (m H K : Mass G) :
    HasDerivAt (fun t : ℝ => functional (fun j d => r j d + t * H j d)
        (fun j d => r j d*m j d + t*K j d)) (derivative r m H K) 0 := by
  have a (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t*y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
  have b (j) : HasDerivAt (fun t : ℝ =>
      (r j false*m j false + t*K j false)/(r j false + t*H j false))
      ((K j false - m j false*H j false)/r j false) 0 := by
    have z := (pos j false).ne'
    convert (a _ (K j false)).div (a _ (H j false)) (by simpa using z) using 1
    simp only [zero_mul,add_zero]
    field_simp
  let N := fun t : ℝ => ∑ j, (r j true*m j true + t*K j true -
    (r j true + t*H j true)*((r j false*m j false + t*K j false)/(r j false+t*H j false)))
  let A := fun j => K j true - m j false * H j true -
    (r j true/r j false)*(K j false - m j false*H j false)
  have dN : HasDerivAt N (∑ j, A j) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    convert (a _ (K j true)).fun_sub ((a _ (H j true)).mul (b j)) using 1
    simp only [A,zero_mul,add_zero,mul_div_cancel_left₀ _ (pos j false).ne']
    ring
  have dD : HasDerivAt (fun t : ℝ => ∑ j, (r j true + t*H j true)) (share H) 0 :=
    HasDerivAt.fun_sum fun _ _ => a _ _
  have z := (sharePos pos).ne'
  have val : N 0 = target r m * share r := by
    unfold target
    rw [div_mul_cancel₀ _ z]
    apply sum_congr rfl
    intro j _
    simp [mul_div_cancel_left₀ _ (pos j false).ne',mul_sub]
  convert dN.div dD (by simpa [share] using z) using 1
  · rfl
  rw [val]
  have eq : derivative r m H K = ((∑ j, A j) - target r m * share H)/share r := by
    unfold derivative
    congr 1
    rw [share,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold A; ring
  rw [eq]
  simp only [zero_mul,add_zero]
  change _ = ((∑ j, A j)*share r - target r m*share r*share H)/share r^2
  field_simp

/-- A single treated score plus the individual control residual scores.
    Each component has zero population mean. -/
abbrev Vec (G : Type*) := EuclideanSpace ℝ (Option G)

omit [Nonempty G] in
noncomputable def parts (m : Mass G) (τ : ℝ) (H K : Mass G) : Vec G :=
  WithLp.toLp 2 fun
    | none => ∑ j, (K j true - (m j false + τ)*H j true)
    | some j => K j false - m j false*H j false

noncomputable def project (z : Vec G) (a : G → ℝ) (p : ℝ) :=
  (z none - ∑ j, a j*z (some j))/p

omit [Nonempty G] in
theorem influence (r m H K : Mass G) :
    project (parts m (target r m) H K) (fun j => r j true/r j false) (share r) =
    derivative r m H K := by
  unfold derivative
  rw [sum_sub_distrib]
  rfl

variable (L : Submodule ℝ (G → ℝ))

/-- Exact sample representation. The weights in it need only converge,
    without a rate, for the control residual terms to have a fixed limit. -/
theorem expansion (R W m : Mass G) (τ : ℝ) (pos : Positive R)
    (model : (fun j => m j false) ∈ L) :
    estimate L R W - τ =
      project (parts m τ R W) (fun j => exp (fit L R j)) (share R) := by
  have z := (sharePos pos).ne'
  have b := balance L pos model
  change _ = ((∑ j, (W j true - (m j false + τ)*R j true)) -
    ∑ j, exp (fit L R j)*(W j false - m j false*R j false))/share R
  rw [estimate,div_sub' z]
  congr 1
  have c (j) : exp (fit L R j)*(m j false*R j false) =
      R j false*exp (fit L R j)*m j false := by ring
  simp only [mul_sub,sum_sub_distrib,c,b,add_mul,sum_add_distrib,share,← mul_sum]
  simp_rw [mul_comm (m _ false)]
  ring

end TopicsSampling.Entropy
