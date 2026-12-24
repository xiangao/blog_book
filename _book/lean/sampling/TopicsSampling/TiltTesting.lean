module
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
open MeasureTheory Set Filter Real Finset
namespace TopicsSampling.Tilt

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- With a likelihood ratio l, the smaller of the two likelihoods
    dominates l-l²/4. This avoids a separate total variation lemma. -/
theorem testing (u v x l : ℝ) (hl : 0 ≤ l) :
    (l-l^2/4)*|u-v| ≤ |x-u|+l*|x-v| := by
  have a : l-l^2/4 ≤ min 1 l := le_min (by nlinarith [sq_nonneg (l-2)]) (by nlinarith)
  have e : |u-v| ≤ |x-u|+|x-v| := by
    rw [abs_sub_comm x u]; exact abs_sub_le _ _ _
  calc
    _ ≤ min 1 l * (|x-u|+|x-v|) :=
      mul_le_mul a e (abs_nonneg _) (le_min zero_le_one hl)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))

theorem pairRisk (P : Measure Ω) (L T : Ω → ℝ) (u v : ℝ) (pos : 0 ≤ᵐ[P] L)
    (m : (∫ x, L x ∂P) = 1) (i : Integrable (fun x => (L x)^2) P)
    (b : (∫ x, (L x)^2 ∂P) ≤ 2)
    (l : Integrable (fun x => |T x-u|) P) (r : Integrable (fun x => L x*|T x-v|) P) :
    |u-v|/4 ≤ max (∫ x, |T x-u| ∂P) (∫ x, L x*|T x-v| ∂P) := by
  have j : Integrable L P := by
    by_contra h; rw [integral_undef h] at m; norm_num at m
  have h := integral_mono_ae ((j.sub (i.div_const 4)).mul_const |u-v|) (l.add r)
    (by filter_upwards [pos] with x hx; exact testing _ _ _ _ hx)
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_mul_const,integral_sub j (i.div_const 4),integral_div,m,integral_add l r] at h
  have c := mul_le_mul_of_nonneg_right b (abs_nonneg (u-v))
  rcases le_total (∫ x, |T x-u| ∂P) (∫ x, L x*|T x-v| ∂P) with e|e
  · rw [max_eq_right e]; linarith
  · rw [max_eq_left e]; linarith

noncomputable def likelihood (l : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) :=
  ∏ i, l (x i)

noncomputable def iid (P : Measure Ω) (n : ℕ) := Measure.pi (fun _ : Fin n => P)

/-- A single-observation second moment 1+b with n*b at most 1/2
    implies the product experiment has likelihood second moment ≤ 2. -/
theorem experiment (l : Ω → ℝ) (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (small : n*b ≤ 1/2)
    (pos : 0 ≤ᵐ[P] l) (first : (∫ x, l x ∂P) = 1)
    (sq : Integrable (fun x => l x^2) P)
    (second : (∫ x, l x^2 ∂P) = 1+b) :
    0 ≤ᵐ[iid P n] likelihood l ∧
    (∫ x, likelihood l x ∂iid P n) = 1 ∧
    Integrable (fun x => (likelihood l x)^2) (iid P n) ∧
    (∫ x, (likelihood l x)^2 ∂iid P n) ≤ 2 := by
  unfold iid likelihood
  have nonneg : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => P), ∀ i, 0 ≤ l (x i) := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae pos
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [nonneg] with x hx
    exact prod_nonneg (fun j _ => hx j)
  · rw [integral_fintype_prod_eq_pow l,first,one_pow]
  · simp_rw [← Finset.prod_pow]
    exact Integrable.fintype_prod (f:=fun _ : Fin n => fun x => l x^2) (fun _ => sq)
  · simp_rw [← Finset.prod_pow]
    rw [integral_fintype_prod_eq_pow (fun x => l x^2),second,Fintype.card_fin]
    calc
      _ ≤ (exp b)^n := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp b]) _
      _ = exp (n*b) := (exp_nat_mul _ _).symm
      _ ≤ exp (1/2) := exp_le_exp.mpr small
      _ ≤ 2 := by exact (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).trans (by norm_num)

end TopicsSampling.Tilt
