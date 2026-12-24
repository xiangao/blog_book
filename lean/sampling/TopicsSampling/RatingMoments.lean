module
public import TopicsSampling.OrdinalLaw

@[expose] public section
open Real Finset
namespace TopicsSampling.Ratings
noncomputable section

variable {I : Type*} [Fintype I] {p y : I → ℝ} {m : ℝ}

def var (p y : I → ℝ) (m : ℝ) := ∑ i, p i*(y i-m)^2

theorem center (mass : ∑ i, p i = 1) (mean : ∑ i, p i*y i = m) (u : ℝ) :
    var p y u = var p y m + (m-u)^2 := by
  calc
    _ = ∑ i, (p i*(y i-m)^2 + p i*y i*(2*(m-u)) + p i*(u^2-m^2)) := by
        apply sum_congr rfl
        intros
        ring
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,mean,mass]; unfold var; ring

/-- Twice the expected negative Gaussian log likelihood, up to the
    constant log(2π). The variance v belongs to the working model. -/
def risk (p y : I → ℝ) (u v : ℝ) := ∑ i, p i*(log v+(y i-u)^2/v)

theorem average (mass : ∑ i, p i = 1) (u v : ℝ) :
    risk p y u v = log v + var p y u / v := by
  simp only [risk,var,mul_add,sum_add_distrib,← sum_mul,mass,one_mul,← mul_div_assoc,sum_div]

theorem projection (mass : ∑ i, p i = 1) (mean : ∑ i, p i*y i = m)
    (pos : 0 < var p y m) {u v : ℝ} (hv : 0 < v)
    (ne : u ≠ m ∨ v ≠ var p y m) :
    risk p y m (var p y m) < risk p y u v := by
  rw [average mass,average mass,div_self pos.ne',center mass mean u,add_div]
  rcases ne with h|h
  · have b := log_le_sub_one_of_pos (div_pos pos hv)
    rw [log_div pos.ne' hv.ne'] at b
    linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h.symm)) hv]
  · have b := log_lt_sub_one_of_pos (div_pos pos hv) (mt (div_eq_one_iff_eq hv.ne').mp h.symm)
    rw [log_div pos.ne' hv.ne'] at b
    linarith [div_nonneg (sq_nonneg (m-u)) hv.le]

/-- Equal latent SD can give unequal observed variances even with
    a single common cut. Use indices below the median. -/
theorem compression {a b : ℝ} (lt : a < b) (low : Ordinal.Φ b ≤ 1/2) :
    Ordinal.Φ a*(1-Ordinal.Φ a) < Ordinal.Φ b*(1-Ordinal.Φ b) := by
  have h := Ordinal.strict lt
  nlinarith [mul_pos (sub_pos.mpr h)
    (show 0 < 1-Ordinal.Φ b-Ordinal.Φ a by linarith)]

def bound (m : ℝ) := (m-1)*(7-m)

/-- The total variance and the population bound both add exactly
    the between-subject variance to a within-subject average. -/
theorem pool {J : Type*} [Fintype J] {q z : I → J → ℝ}
    (mass : ∑ i, p i = 1) (mean : ∑ i, p i*y i = m)
    (unit : ∀ i, ∑ j, q i j = 1) (subj : ∀ i, ∑ j, q i j*z i j = y i) :
    (∑ i, p i * var (q i) (z i) m) = (∑ i, p i * var (q i) (z i) (y i)) + var p y m ∧
    bound m = (∑ i, p i*bound (y i)) + var p y m := by
  constructor
  · unfold var
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_add]
    exact congrArg (p i * ·) (center (unit i) (subj i) m)
  · unfold var
    rw [← sum_add_distrib]
    symm
    calc
      _ = ∑ i, (p i*y i*(8-2*m)+p i*(m^2-7)) := by
        apply sum_congr rfl
        intros
        unfold bound
        ring
      _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,mean,mass]; unfold bound; ring

theorem unanimous :
    let y := fun i : Bool => if i then (7:ℝ) else 1
    let p := fun _ : Bool => (1:ℝ)/2
    (∀ i, var p (fun _ => y i) (y i) = 0) ∧ var p y 4 / bound 4 = 1 := by
  norm_num [var,bound,Fintype.sum_bool]

end
end TopicsSampling.Ratings
