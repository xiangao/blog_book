import TopicsLean.Bias

namespace TopicsLean.ARBenchmark
open Finset

/-- After projecting on instrument and all nonbenchmark controls,
    let Y,D and B be outcome, schooling and benchmark columns. -/
theorem transformed {N : Type*} [Fintype N] (Y D B : N → ℝ) (t : ℝ) :
    (∑ i, (Y i-t*D i)^2) = (∑ i, Y i^2) - 2*t*(∑ i, Y i*D i) + t^2*∑ i, D i^2 ∧
    (∑ i, B i*(Y i-t*D i)) = (∑ i, B i*Y i) - t*∑ i, B i*D i := by
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  constructor <;> exact sum_congr rfl fun i _ => by ring

/-- a=YY, b=YD, c=DD, h=BB, p=BY and q=BD. -/
noncomputable def strength (a b c h p q t : ℝ) :=
  (p-t*q)^2/(h*(a-2*t*b+t^2*c))
noncomputable def envelope (a b c h p q : ℝ) :=
  (c*p^2-2*b*p*q+a*q^2)/(h*(a*c-b^2))

theorem positive (a b c t : ℝ) (hc : 0 < c) (det : 0 < a*c-b^2) :
    0 < a-2*t*b+t^2*c := by
  apply pos_of_mul_pos_left _ hc.le
  nlinarith [sq_nonneg (c*t-b)]

theorem gap (a b c h p q t : ℝ) (hc : 0 < c) (hh : 0 < h) (det : 0 < a*c-b^2) :
    envelope a b c h p q - strength a b c h p q t =
    ((c*p-b*q)*t - (b*p-a*q))^2/(h*(a*c-b^2)*(a-2*t*b+t^2*c)) := by
  have z := positive a b c t hc det
  unfold envelope strength
  field_simp
  ring

/-- A global bound without assuming a finite search interval or
    unimodality. The projection coefficient on Y must be nonzero
    for the displayed finite maximizer to be defined. -/
theorem maximum (a b c h p q : ℝ) (hc : 0 < c) (hh : 0 < h) (det : 0 < a*c-b^2) :
    (∀ t, strength a b c h p q t ≤ envelope a b c h p q) ∧
    (c*p-b*q ≠ 0 →
     strength a b c h p q ((b*p-a*q)/(c*p-b*q)) = envelope a b c h p q) := by
  constructor
  · intro t
    rw [← sub_nonneg,gap a b c h p q t hc hh det]
    exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hh det) (positive a b c t hc det)).le
  · intro hne
    symm
    rw [← sub_eq_zero,gap a b c h p q _ hc hh det,mul_div_cancel₀ _ hne,sub_self]
    simp

/-- When the coefficient on Y vanishes the limiting direction D
    gives the upper bound. The finite search can miss it. -/
theorem limitDirection (a b c h p q : ℝ) (hc : 0 < c) (hh : 0 < h)
    (det : 0 < a*c-b^2) (zero : c*p-b*q = 0) :
    envelope a b c h p q = q^2/(h*c) := by
  unfold envelope
  field_simp
  linear_combination h * (c*p-b*q) * zero

open Filter Topology

theorem asymptote (a b c h p q : ℝ) (hc : 0 < c) (hh : 0 < h)
    (det : 0 < a*c-b^2) (zero : c*p-b*q = 0) :
    Tendsto (strength a b c h p q) atTop (𝓝 (envelope a b c h p q)) := by
  rw [limitDirection _ _ _ _ _ _ hc hh det zero]
  let g := fun u : ℝ => (u*p-q)^2/(h*(a*u^2-2*u*b+c))
  have hg : ContinuousAt g 0 := by
    unfold g
    fun_prop (disch := simp [hh.ne', hc.ne'])
  have L : Tendsto (fun t : ℝ => g t⁻¹) atTop (𝓝 (g 0)) :=
    hg.tendsto.comp tendsto_inv_atTop_zero
  rw [show g 0 = q^2/(h*c) by simp [g]] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hp := positive a b c t hc det
  unfold g strength
  have e : a*(t⁻¹)^2-2*t⁻¹*b+c = (a-2*t*b+t^2*c)/t^2 := by field_simp;ring
  rw [e]
  field_simp

end TopicsLean.ARBenchmark
