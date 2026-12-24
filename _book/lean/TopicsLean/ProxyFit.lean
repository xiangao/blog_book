import TopicsLean.Bridge

namespace TopicsLean.Proxies
open Finset Filter
open scoped Topology

variable {I : Type*} [Fintype I]

noncomputable def cross (q x y : I → ℝ) := ∑ i, q i * x i * y i

def orth (q a z e : I → ℝ) :=
  cross q 1 e = 0 ∧ cross q a e = 0 ∧ cross q z e = 0

/-- The two sets of normal equations differ in the instrument used
    in the last row and in which regressor enters the residual. -/
theorem equations (q a w z s r : I → ℝ) (u v t c : ℝ)
    (first : orth q a z (w-s)) (fitted : ∀ i, s i = u + v*a i + t*z i)
    (rank : t ≠ 0) :
    orth q a s (r+c • (w-s)) ↔ orth q a z r := by
  have shift (x : I → ℝ) (h : cross q x (w-s) = 0) :
      cross q x (r+c • (w-s)) = cross q x r := by
    have k : cross q x (r+c • (w-s)) = cross q x r + c*cross q x (w-s) := by
      unfold cross
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [k,h,mul_zero,add_zero]
  have lin (e : I → ℝ) :
      cross q s e = u*cross q 1 e + v*cross q a e + t*cross q z e := by
    unfold cross
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [fitted,Pi.one_apply]; ring
  rcases first with ⟨p,h,k⟩
  unfold orth
  rw [lin,shift 1 p,shift a h,shift z k]
  constructor <;> rintro ⟨x,y,d⟩
  · simp [x,y,rank] at d
    exact ⟨x,y,d⟩
  · exact ⟨x,y,by rw [x,y,d]; ring⟩

/-- Any normal-equation solution in the second stage minimizes weighted
    squared loss. The comparison adds an arbitrary fitted linear form. -/
theorem loss (q a s e : I → ℝ) (h : orth q a s e) (mass : ∀ i, 0 ≤ q i) (u v t : ℝ) :
    ∑ i, q i*(e i)^2 ≤ ∑ i, q i*(e i - (u + v*a i + t*s i))^2 := by
  have id : (∑ i, q i*(e i - (u + v*a i + t*s i))^2) =
      (∑ i, q i*(e i)^2) + (∑ i, q i*(u + v*a i + t*s i)^2)
      - 2*(u*cross q 1 e + v*cross q a e + t*cross q s e) := by
    unfold cross
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,
        mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.one_apply]; ring
  rw [id,h.1,h.2.1,h.2.2]
  have b := sum_nonneg (s:=univ) fun i _ => mul_nonneg (mass i) (sq_nonneg (u+v*a i+t*s i))
  linarith

/-- The estimated coefficient equals the reduced-form ratio because
    replacing Z by the fitted proxy is a change of basis. -/
theorem basis (a z y₀ ya yz w₀ wa wz : ℝ) (rank : wz ≠ 0) :
    (y₀ - yz/wz*w₀) + (ya-yz/wz*wa)*a + yz/wz*(w₀+wa*a+wz*z) =
      y₀ + ya*a + yz*z := by field_simp; ring

/-- A marginal association with the outcome cannot test exclusion.
    Add a direct effect k*Z and refit the two reduced forms. -/
theorem failure (b u w a z k : ℝ) (rank : w*z ≠ 0) :
    b+u*a - (u*z+k)/(w*z)*(w*a) = b-k*a/z := by
  obtain ⟨hw,hz⟩ := mul_ne_zero_iff.mp rank
  field_simp
  ring

/-- The dual instrument L satisfies E[L]=E[LW]=0 and E[LA]=1.
    Differentiate the IV equations for an arbitrary case-weight path.
    Differentiating only the second stage would use the wrong residual. -/
theorem sensitivity (q dq L a w e : I → ℝ) (u v r : ℝ)
    (h₀ : cross q L 1 = 0) (h₁ : cross q L a = 1) (h₂ : cross q L w = 0)
    (score : ∑ i, L i * (dq i*e i - q i*(u+v*a i+r*w i)) = 0) :
    v = cross dq L e := by
  have id : (∑ i, L i * (dq i*e i - q i*(u+v*a i+r*w i))) =
      cross dq L e - (u*cross q L 1 + v*cross q L a + r*cross q L w) := by
    unfold cross
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.one_apply]; ring
  rw [id,h₀,h₁,h₂] at score
  linarith

/-- Differentiate along a path of case weights. L is formed once at
    zero and stays in the span of the instruments along the path. -/
theorem path (q : I → ℝ → ℝ) (dq L a w y : I → ℝ) (f b c : ℝ → ℝ)
    (u v r : ℝ) (hq : ∀ i, HasDerivAt (q i) (dq i) 0)
    (hf : HasDerivAt f u 0) (hb : HasDerivAt b v 0) (hc : HasDerivAt c r 0)
    (h₀ : cross (fun i => q i 0) L 1 = 0)
    (h₁ : cross (fun i => q i 0) L a = 1) (h₂ : cross (fun i => q i 0) L w = 0)
    (eq : ∀ᶠ t in 𝓝 (0:ℝ), ∑ i, L i * (q i t *
      (y i - (f t+b t*a i+c t*w i))) = 0) :
    v = cross dq L (fun i => y i - (f 0+b 0*a i+c 0*w i)) := by
  apply sensitivity _ _ _ _ _ _ u v r h₀ h₁ h₂
  have d := HasDerivAt.sum (u:=univ) fun i _ =>
    ((hq i).mul (((hf.add (hb.mul_const (a i))).add (hc.mul_const (w i))).const_sub
      (y i))).const_mul (L i)
  have k := d.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq eq)
  refine Eq.trans ?_ k
  exact sum_congr rfl fun i _ => by ring

end TopicsLean.Proxies
