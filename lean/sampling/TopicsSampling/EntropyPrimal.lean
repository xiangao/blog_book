module
public import TopicsSampling.EntropyLaw

@[expose] public section
open Real Finset MeasureTheory
namespace TopicsSampling.Entropy
open OverlapLimit

/-- Supporting line to x log x at exp u, also valid at zero. -/
theorem tangent (u x : ℝ) (hx : 0 ≤ x) :
    x*u+x-exp u ≤ x*log x ∧ (x ≠ exp u → x*u+x-exp u < x*log x) := by
  rcases hx.eq_or_lt with e|e
  · subst x
    simp [exp_pos u, (exp_pos u).le]
  have p := exp_pos u
  have a (ne : x ≠ exp u) : x*u+x-exp u < x*log x := by
    have z := log_lt_sub_one_of_pos (div_pos p e) (mt (div_eq_one_iff_eq e.ne').mp (Ne.symm ne))
    rw [log_div p.ne' e.ne',log_exp] at z
    have k := mul_lt_mul_of_pos_left z e
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ e.ne'] at k
    linarith
  refine ⟨?_,a⟩
  by_cases h : x = exp u
  · rw [h,log_exp,add_sub_cancel_right]
  exact (a h).le

variable {G : Type*} [Fintype G] (L : Submodule ℝ (G → ℝ))

/-- Compare any nonnegative control weights with the exponential tilt.
    The competitor can assign different weights within each cell. -/
theorem primal {I : Type*} [Fintype I] (g : I → G) (x : I → ℝ)
    {r : Mass G} (pos : Positive r) (one : (1 : G → ℝ) ∈ L)
    (base : ∀ v : G → ℝ, ∑ i, v (g i) = ∑ j, r j false * v j)
    (hx : ∀ i, 0 ≤ x i)
    (eq : ∀ v ∈ L, ∑ i, x i*v (g i) = ∑ j, r j true*v j) :
    let u := fit L r
    let w := fun i => exp (u (g i))
    (∀ v ∈ L, ∑ i, w i*v (g i) = ∑ j, r j true*v j) ∧
    ((∃ i, x i ≠ w i) → ∑ i, w i*log (w i) < ∑ i, x i*log (x i)) := by
  intro u w
  have bw (v) (hv : v ∈ L) : ∑ i, w i*v (g i) = ∑ j, r j true*v j := by
    rw [← balance L pos hv]
    simp_rw [mul_assoc]
    exact base (fun j => exp (u j)*v j)
  refine ⟨bw,?_⟩
  rintro ⟨i,hi⟩
  have h := sum_lt_sum (s := univ) (fun j _ => (tangent (u (g j)) _ (hx j)).1)
    ⟨i,mem_univ _,(tangent _ _ (hx i)).2 hi⟩
  have hu : u ∈ L := (solution L pos).1
  have mt : ∑ i, x i = ∑ i, w i := by
    simpa using (eq _ one).trans (bw _ one).symm
  rw [sum_sub_distrib,sum_add_distrib,eq _ hu,mt,← bw _ hu] at h
  simpa only [w,log_exp,add_sub_cancel_right] using h

variable {Ω S : Type*} [MeasurableSpace Ω] [DecidableEq G] {P : Measure Ω}
    {g : S → G} {d : S → Bool} {y : S → ℝ} {Y : Bool → S → ℝ}
    {r m : Mass G} {Z : Ω → S}

/-- Only the untreated potential mean needs transport to the treated.
    Subtract the control contribution from the entire stratum. -/
theorem identify (h : Design P Z g d y Y r m)
    (iy : ∀ j t, Integrable (response g d (Y t) j t ∘ Z) P) :
    target r m = (∫ ω, if d (Z ω) = true then
      Y true (Z ω) - Y false (Z ω) else 0 ∂P) / share r := by
  have e (ω) : (if d (Z ω) = true then Y true (Z ω) - Y false (Z ω) else 0) =
      ∑ j, (response g d (Y true) j true (Z ω) -
        (part g j (Z ω) * Y false (Z ω) - response g d (Y false) j false (Z ω))) := by
    cases k : d (Z ω) <;> simp [response,part,indicator,k,ite_mul,sum_sub_distrib]
  simp_rw [e]
  rw [integral_finsetSum (f := fun j ω => response g d (Y true) j true (Z ω) -
    (part g j (Z ω) * Y false (Z ω) - response g d (Y false) j false (Z ω)))
    univ (fun j _ => (iy j true).sub ((h.moment j false).sub (iy j false)))]
  unfold target
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [Function.comp_def] at iy
  have int : Integrable (fun ω => part g j (Z ω) * Y false (Z ω) -
      response g d (Y false) j false (Z ω)) P := (h.moment j false).sub (iy j false)
  rw [integral_sub (iy j true) int,
      integral_sub (h.moment j false) (iy j false),h.exchange,h.exchange,h.mean,size]
  ring

end TopicsSampling.Entropy
