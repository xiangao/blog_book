import TopicsLean.ExposureScore

namespace TopicsLean.Exposure
open Real Finset
noncomputable section

theorem power (z g t d : ℝ) (ht : 0 < t) (hd : 0 < d) :
    exp (z+g*log t) = exp z*t^g ∧
    exp (z+g*log (d*t))/exp (z+g*log t) = d^g := by
  constructor
  · rw [exp_add,rpow_def_of_pos ht,mul_comm g]
  rw [← exp_sub,log_mul hd.ne' ht.ne',rpow_def_of_pos hd]
  congr 1
  ring

theorem change (d g : ℝ) (hd : 1 < d) :
    (1 < d^g ↔ 0 < g) ∧ (d^g < d ↔ g < 1) := by
  constructor
  · simpa using (rpow_lt_rpow_left_iff (y:=0) (z:=g) hd)
  simpa using (rpow_lt_rpow_left_iff (y:=g) (z:=1) hd)

/-- Each entry of the negative derivative and each product of score
    components agrees before any summation or finite-sample adjustment. -/
theorem sandwichParts (x u y t z : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => t*x*(y/t-exp (z+s*u))) (-(x*u*exp (z+log t))) 0 ∧
    HasDerivAt (fun s => x*(y-exp (z+s*u+log t))) (-(x*u*exp (z+log t))) 0 ∧
    (t*x*(y/t-exp z))*(t*u*(y/t-exp z)) =
      (x*(y-exp (z+log t)))*(u*(y-exp (z+log t))) := by
  have h : HasDerivAt (fun s => x*(y-exp (z+s*u+log t))) (-(x*u*exp (z+log t))) 0 := by
    convert ((((((hasDerivAt_id' (0:ℝ)).mul_const u).const_add z).add_const (log t)).exp).const_sub y).const_mul x using 1
    simp only [zero_mul,add_zero]
    ring
  have e : (fun s => t*x*(y/t-exp (z+s*u))) = fun s => x*(y-exp (z+s*u+log t)) :=
    funext fun _ => (rateScore _ _ _ _ ht).1
  rw [e,(rateScore x y t z ht).1,(rateScore u y t z ht).1]
  exact ⟨h,h,rfl⟩

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- The free age slope at a specified elasticity depends on the
    ratio of two exposure power sums. -/
theorem ageDrift (l : I → ℝ) (k : J → ℝ) (n m s : ℝ) :
    HasDerivAt (fun t => (n-log (W k t))-(m-log (W l t)))
      (M l s/W l s-M k s/W k s) s := by
  convert ((((massDerivative k s).log (posW k s).ne').const_sub n).sub
    (((massDerivative l s).log (posW l s).ne').const_sub m)) using 1
  ring

theorem unique (l : I → ℝ) (k : J → ℝ) (r q n m : ℝ)
    (hn : 0 < n) (hm : 0 < m) (h : (∃ i j, l i ≠ l j) ∨ (∃ i j, k i ≠ k j)) :
    StrictAnti (fun s => slope l r n s + slope k q m s) := by
  apply strictAnti_of_deriv_neg
  intro s
  rw [((slopeDerivative l r n s).add (slopeDerivative k q m s)).deriv]
  have nn : 0 ≤ info l n s := sum_nonneg fun i _ =>
    mul_nonneg (mul_pos (div_pos hn (posW l s)) (exp_pos _)).le (sq_nonneg _)
  have mm : 0 ≤ info k m s := sum_nonneg fun i _ =>
    mul_nonneg (mul_pos (div_pos hm (posW k s)) (exp_pos _)).le (sq_nonneg _)
  rcases h with a|b
  · linarith [(informative l n s hn).mpr a,mm]
  linarith [(informative k m s hm).mpr b,nn]

end
end TopicsLean.Exposure
