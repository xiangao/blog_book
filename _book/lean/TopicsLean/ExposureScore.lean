import TopicsLean.Exposure

namespace TopicsLean.Exposure
open Real Finset PoissonFE
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

def W (l : I → ℝ) (s : ℝ) := ∑ i, exp (s*l i)
def M (l : I → ℝ) (s : ℝ) := ∑ i, exp (s*l i)*l i
def Q (l : I → ℝ) (s : ℝ) := ∑ i, exp (s*l i)*l i^2
def prof (l : I → ℝ) (r n s : ℝ) := s*r-n*log (W l s)+(n*log n-n)
def slope (l : I → ℝ) (r n s : ℝ) := r-n*(M l s/W l s)
def fitted (l : I → ℝ) (n s : ℝ) (i : I) := n/W l s*exp (s*l i)
def info (l : I → ℝ) (n s : ℝ) :=
  ∑ i, fitted l n s i * (l i-M l s/W l s)^2

theorem posW (l : I → ℝ) (s : ℝ) : 0 < W l s :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem groupProfile (l y : I → ℝ) (s : ℝ) (hy : 0 < ∑ i, y i) :
    IsGreatest (Set.range (fun a => ∑ i, (y i*(s*l i+a)-exp (a+s*l i))))
      (prof l (∑ i, y i*l i) (∑ i, y i) s) := by
  have e : (fun a => ∑ i, (y i*(s*l i+a)-exp (a+s*l i))) =
      logLik (s*∑ i, y i*l i) (∑ i, y i) (W l s) := by
    ext a
    rw [expand y (fun i => s*l i)]
    simp [mul_sum,mul_left_comm,W]
  rw [e]
  exact profile _ _ _ hy (posW _ _)

omit [Nonempty I] in
theorem massDerivative (l : I → ℝ) (s : ℝ) : HasDerivAt (W l) (M l s) s := by
  apply HasDerivAt.sum
  intro i _
  simpa using ((hasDerivAt_id' s).mul_const (l i)).exp

omit [Nonempty I] in
theorem firstDerivative (l : I → ℝ) (s : ℝ) : HasDerivAt (M l) (Q l s) s := by
  apply HasDerivAt.sum
  intro i _
  simpa [sq,mul_assoc] using (((hasDerivAt_id' s).mul_const (l i)).exp.mul_const (l i))

theorem profDerivative (l : I → ℝ) (r n s : ℝ) :
    HasDerivAt (prof l r n) (slope l r n s) s := by
  unfold prof slope
  simpa only [one_mul] using (((hasDerivAt_id' s).mul_const r).sub
    (((massDerivative l s).log (posW l s).ne').const_mul n)).add_const (n*log n-n)

theorem slopeDerivative (l : I → ℝ) (r n s : ℝ) :
    HasDerivAt (slope l r n) (-info l n s) s := by
  have h := (((firstDerivative l s).div (massDerivative l s)
    (posW l s).ne').const_mul n).const_sub r
  have p := posW l s
  have e : ∑ i, exp (s*l i)*l i = (∑ i, exp (s*l i))*(M l s/W l s) :=
    (mul_div_cancel₀ (M l s) p.ne').symm
  have d : info l n s = n/W l s*(Q l s-W l s*(M l s/W l s)^2) := by
    unfold info fitted
    simp only [mul_assoc,← mul_sum]
    rw [information _ _ _ e]
    rfl
  rw [d]
  convert h using 1
  field_simp
  ring

theorem informative (l : I → ℝ) (n s : ℝ) (hn : 0 < n) :
    0 < info l n s ↔ ∃ i j, l i ≠ l j := by
  have p (i) : 0 < fitted l n s i := mul_pos (div_pos hn (posW l s)) (exp_pos _)
  constructor
  · intro h
    by_contra! bad
    have c (i) : M l s/W l s = l i := by
      rw [div_eq_iff (posW l s).ne',M,W,mul_sum]
      exact sum_congr rfl fun j _ => by rw [bad j i,mul_comm]
    have z : info l n s = 0 := sum_eq_zero fun i _ => by rw [c i];ring
    exact h.ne' z
  rintro ⟨i,j,ne⟩
  have d : ∃ k, l k ≠ M l s/W l s := by
    by_contra! eq
    exact ne ((eq i).trans (eq j).symm)
  obtain ⟨k,hk⟩ := d
  exact sum_pos' (fun i _ => mul_nonneg (p i).le (sq_nonneg _))
    ⟨k,mem_univ _,mul_pos (p k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩

end
end TopicsLean.Exposure
