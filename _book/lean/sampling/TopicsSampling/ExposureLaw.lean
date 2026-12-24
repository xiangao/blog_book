module
public import TopicsSampling.Ratio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology
namespace TopicsSampling.Exposure
noncomputable section
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} {X : ℕ → Ω → S}

def contrast (X : ℕ → Ω → S) (y t : Bool → S → ℝ) (n : ℕ) (w : Ω) :=
  log (Ratio.fit X (y true) (t true) n w) - log (Ratio.fit X (y false) (t false) n w)

/-- Group-specific numerator and denominator include group indicators.
    Allow alternative offsets and arbitrary dependence within a row.
    For raw counts use M = E[T^γ | G] and D = 1. For a unit offset
    keep M and use D = E[T | G]. For the unweighted rate use
    M = E[T^(γ-1) | G] and D = 1. -/
theorem groupLimit (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (y t : Bool → S → ℝ) (my : ∀ g, Measurable (y g)) (mt : ∀ g, Measurable (t g))
    (iy : ∀ g, Integrable (y g ∘ X 0) P) (it : ∀ g, Integrable (t g ∘ X 0) P)
    (p a M D : Bool → ℝ) (hp : ∀ g, 0 < p g) (hm : ∀ g, 0 < M g) (hd : ∀ g, 0 < D g)
    (num : ∀ g, ∫ w, y g (X 0 w) ∂P = p g*exp (a g)*M g)
    (den : ∀ g, ∫ w, t g (X 0 w) ∂P = p g*D g) :
    ∀ᵐ w ∂P, (∀ᶠ n in atTop, ∀ g, 0 < Ratio.avg X (t g) n w ∧
       0 < Ratio.fit X (y g) (t g) n w) ∧
      Tendsto (fun n => contrast X y t n w) atTop
        (𝓝 (a true-a false + (log (M true/D true)-log (M false/D false)))) := by
  have one (g : Bool) : ∀ᵐ w ∂P,
      (∀ᶠ n in atTop, 0 < Ratio.avg X (t g) n w ∧ 0 < Ratio.fit X (y g) (t g) n w) ∧
      Tendsto (fun n => log (Ratio.fit X (y g) (t g) n w)) atTop
        (𝓝 (a g+log (M g/D g))) := by
    have q := mul_pos (exp_pos (a g)) (div_pos (hm g) (hd g))
    have eq : ∫ w, y g (X 0 w) ∂P = p g*D g*(exp (a g)*(M g/D g)) := by
      rw [num]
      have := hd g
      field_simp
    filter_upwards [Ratio.consistent ind idn (my g) (mt g) (iy g) (it g)
      (mul_pos (hp g) (hd g)) (den g) eq] with w h
    have l := h.2.log q.ne'
    rw [log_mul (exp_pos _).ne' (div_pos (hm g) (hd g)).ne',log_exp] at l
    exact ⟨h.1.and (h.2.eventually_const_lt q),l⟩
  filter_upwards [one true,one false] with w h k
  refine ⟨?_,?_⟩
  · filter_upwards [h.1,k.1] with n hn kn g
    cases g
    · exact kn
    exact hn
  have l := h.2.sub k.2
  rw [show a true-a false+(log (M true/D true)-log (M false/D false)) =
    (a true+log (M true/D true))-(a false+log (M false/D false)) by ring]
  exact l

variable {I : Type*} [Fintype I]

/-- For a fixed group and proportional independent counts, compare
    variances of every linear unbiased estimator of the common rate. -/
theorem precision (Y : I → Ω → ℝ) (ind : iIndepFun Y P)
    (i : ∀ j, MemLp (Y j) 2 P) (t a : I → ℝ) (r : ℝ)
    (hr : 0 < r) (ht : ∀ j, 0 < t j) (var : ∀ j, Var[Y j;P] = r*t j)
    (total : 0 < ∑ j, t j) (norm : ∑ j, a j*t j = 1) :
    Var[fun w => ∑ j, a j*Y j w;P] - r/(∑ j, t j) =
      r*∑ j, t j*(a j-1/(∑ k, t k))^2 ∧
    (Var[fun w => ∑ j, a j*Y j w;P] = r/(∑ j, t j) ↔ ∀ j, a j = 1/(∑ k, t k)) := by
  let T := ∑ j, t j
  have eq : Var[fun w => ∑ j, a j*Y j w;P] - r/T =
      r*∑ j, t j*(a j-1/T)^2 := by
    rw [show (fun w => ∑ j, a j*Y j w) = ∑ j, fun w => a j*Y j w
        by ext; simp [Finset.sum_apply],
      IndepFun.variance_sum (fun j _ => (i j).const_mul _) (fun j _ k _ ne =>
        (ind.indepFun ne).comp (measurable_const.mul measurable_id)
          (measurable_const.mul measurable_id))]
    have e (j) : t j*(a j-1/T)^2 = (a j)^2*t j - a j*t j*(2/T)+t j*(1/T^2) := by ring
    simp only [variance_const_mul,var,e,sum_add_distrib,sum_sub_distrib,← sum_mul,norm]
    simp_rw [mul_left_comm ((a _)^2) r,← mul_sum]
    unfold T
    field_simp
    ring
  refine ⟨eq,?_⟩
  rw [← sub_eq_zero,eq,mul_eq_zero,or_iff_right hr.ne',sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (ht j).le (sq_nonneg _))]
  simp [T,(ht _).ne',sub_eq_zero]

end
end TopicsSampling.Exposure
