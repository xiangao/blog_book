module
public import TopicsSampling.FoldLimit

@[expose] public section
open MeasureTheory Real Filter Finset
namespace TopicsSampling.Tilt
noncomputable section
variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The centered oracle scores have been divided by √δ. We need only
    a second moment bound and orthogonality within each row of the array. -/
theorem oracle (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) {C L : ℝ} (hl : 0 < L)
    (i : ∀ a ∈ range n, ∀ b ∈ range n, Integrable (fun w => X a w * X b w) P)
    (o : ∀ a ∈ range n, ∀ b ∈ range n, a ≠ b → (∫ w, X a w * X b w ∂P) = 0)
    (m : ∀ a ∈ range n, (∫ w, X a w * X a w ∂P) ≤ C) [IsFiniteMeasure P] :
    P.real {w | L ≤ |(√n)⁻¹ * ∑ a ∈ range n, X a w|} ≤ C/L^2 := by
  obtain ⟨j,b⟩ := Fold.second _ _ _ i o
  have u := (sum_le_sum m)
  rw [sum_const,card_range,nsmul_eq_mul] at u
  have a := mul_meas_ge_le_integral_of_nonneg (μ:=P)
    (f:=fun w => (n:ℝ)⁻¹ * (∑ a ∈ range n, X a w)^2)
    (ae_of_all _ (fun _ => by positivity)) (j.const_mul _) (L^2)
  rw [integral_const_mul,b] at a
  refine (measureReal_mono ?_).trans ((le_div_iff₀' (by positivity)).mpr (a.trans ?_))
  · intro w hw
    have z := pow_le_pow_left₀ hl.le hw 2
    simpa only [Set.mem_ofPred_eq,sq_abs,mul_pow,inv_pow,sq_sqrt (Nat.cast_nonneg n)] using z
  · rw [inv_mul_le_iff₀ (by positivity)]
    exact u

variable [Fintype K] {J : K → ℕ → Finset ℕ}
  {D : K → ℕ → ℕ → Ω → ℝ} {B : K → ℕ → Ω → ℝ}

/-- The fitted score on fold k is ψ + √δ (X + D + B), where D is
    conditionally centered and B is the scaled conditional drift. -/
theorem rate (v : Fold.Split P J D B) (X : ℕ → ℕ → Ω → ℝ) (δ : ℕ → ℝ)
    (pos : ∀ n, 0 < δ n) {C : ℝ} (hc : 0 ≤ C)
    (i : ∀ n, ∀ a ∈ range n, ∀ b ∈ range n, Integrable (fun w => X n a w * X n b w) P)
    (o : ∀ n, ∀ a ∈ range n, ∀ b ∈ range n, a ≠ b → (∫ w, X n a w * X n b w ∂P) = 0)
    (m : ∀ n, ∀ a ∈ range n, (∫ w, X n a w * X n a w ∂P) ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      P.real {w | L*√(δ n/n) ≤ |√(δ n)*Fold.step J D B (X n) n w|} ≤ ε := by
  intro ε he
  let t := √(2*C/ε+1)
  have ht : 0 < t := by unfold t; positivity
  have u : C/t^2 ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    unfold t
    rw [sq_sqrt (by positivity)]
    field_simp
    linarith
  have h := Fold.finite univ _ (fun k =>
    Fold.combine (Fold.centeredSum (v.valid k)) (Fold.weighted v k))
  refine ⟨t+1,by positivity,?_⟩
  filter_upwards [(Fold.tail.mp h 1 zero_lt_one).eventually_lt_const (half_pos he),
    eventually_gt_atTop 0] with n hn pn
  have a := (oracle (X n) pn ht (i n) (o n) (m n)).trans u
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add a hn.le).trans (by rw [add_halves])))
  intro w hw
  by_cases k : t ≤ |(√n)⁻¹ * ∑ a ∈ range n, X n a w|
  · exact Or.inl k
  right
  have g := Fold.expansion v (X n) 0 n w pn
  simp only [mul_zero,sub_zero] at g
  rw [Set.mem_ofPred_eq,← g]
  have q := pos n
  have r : 0 < √(n:ℝ) := by positivity
  rw [Set.mem_ofPred_eq,sqrt_div q.le,abs_mul,abs_of_pos (sqrt_pos.mpr q),← mul_div_assoc,
    div_le_iff₀ r,mul_comm (t+1),mul_assoc,mul_le_mul_iff_right₀ (sqrt_pos.mpr q)] at hw
  have z := abs_sub_abs_le_abs_sub (√n * Fold.step J D B (X n) n w)
    ((√n)⁻¹ * ∑ a ∈ range n, X n a w)
  rw [abs_mul,abs_of_pos r] at z
  linarith

theorem balance {d : ℝ} (hd : 0 < d) : 1/d + √(d/d^3) = 2/d := by
  rw [show d/d^3 = (1/d)^2 by field_simp,sqrt_sq (by positivity)]
  ring

end
end TopicsSampling.Tilt
