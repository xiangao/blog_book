import TopicsLean.PanelBase

namespace TopicsLean.Panel
open Finset EconometricsGuide.Panel

noncomputable def avg {T : Type*} [Fintype T] (x : T → ℝ) :=
  (∑ t, x t) / Fintype.card T

theorem centered {T : Type*} [Fintype T] [Nonempty T] (x : T → ℝ) :
    ∑ t, (x t - avg x) = 0 := by
  have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg,sum_sub_distrib,hn,mul_div_cancel₀]

theorem orthogonal {T : Type*} [Fintype T] [Nonempty T] (x : T → ℝ) (c : ℝ) :
    ∑ t, (x t - avg x)*c = 0 := by rw [← sum_mul,centered,zero_mul]

/-- Chapter 7. A scalar version of the two coordinate systems. -/
theorem coordinates (x m b c : ℝ) :
    b*(x-m)+c*m = b*x+(c-b)*m ∧ (c-b)+b = c := by constructor <;> ring

theorem quasiResidual (y ybar xb mb md w θ : ℝ) :
    (y-θ*ybar)-(xb-θ*mb)-(1-θ)*(md+w) =
    y-xb-(θ*(ybar-mb)+(1-θ)*(md+w)) := by ring

/-- Chapters 7–10. Unit-specific date sets, any fixed quasi-demeaning
    weights, unrestricted coefficients on unit means, and any additional
    unit-constant predictors w. The between loss can be minimized
    independently of the within slopes. Generalizes Book 1's mundlakFit. -/
theorem quasiMundlak {I K A : Type*} [Fintype I] [Fintype K]
    (T : I → Type*) [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
    (X : ∀ i, Matrix (T i) K ℝ) (y : ∀ i, T i → ℝ)
    (θ : I → ℝ) (w : A → I → ℝ) :
    let m := fun i j => avg (fun t => X i t j)
    let loss := fun b d a => ∑ i, ∑ t,
      ((y i t-θ i*avg (y i))-(dotProduct (X i t) b-θ i*dotProduct (m i) b)
        -(1-θ i)*(dotProduct (m i) d+w a i))^2
    let W := fun b => ∑ i, ∑ t,
      (y i t-avg (y i)-dotProduct (fun j => X i t j-m i j) b)^2
    let B := fun c a => ∑ i, (Fintype.card (T i):ℝ) *
      ((1-θ i)*(avg (y i)-dotProduct (m i) c-w a i))^2
    ∀ b d a, (∀ b' d' a', loss b d a ≤ loss b' d' a') ↔
      (∀ b', W b ≤ W b') ∧ (∀ c a', B (b+d) a ≤ B c a') := by
  intro m loss W B
  have split (b d : K → ℝ) (a : A) : loss b d a = W b + B (b+d) a := by
    dsimp only [loss,W,B]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp_rw [quasiResidual]
    rw [withinProfileSSR, dotProduct_add]
    dsimp only [m,avg]
    ring
  intro b d a
  simp_rw [split]
  constructor
  · intro h
    constructor
    · intro b'
      simpa using h b' ((b+d)-b') a
    · intro c a'
      simpa using h b (c-b) a'
  · rintro ⟨hw,hb⟩ b' d' a'
    exact add_le_add (hw b') (hb (b'+d') a')

/-- Orthogonality to every group constant also characterizes the
    required centering value. -/
theorem meanNecessary {T : Type*} [Fintype T] [Nonempty T] (x : T → ℝ) (m : ℝ) :
    (∑ t, (x t-m) = 0) ↔ m = avg x := by
  have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg,eq_div_iff hn,sum_sub_distrib,sub_eq_zero,sum_const,card_univ,nsmul_eq_mul,mul_comm m,eq_comm]

/-- After dropping the observation x=4, centering on the old sample
    of 0,2,4 produces nonzero residual sum on 0,2. -/
theorem wrongRows :
    let old := avg (![0,2,4] : Fin 3 → ℝ)
    let x : Fin 2 → ℝ := ![0,2]
    (∑ t, (x t-old)) = -2 ∧ (∑ t, (x t-avg x)) = 0 := by
  norm_num [avg,Fin.sum_univ_succ]

/-- The same predictions can be obtained for any time-invariant slope
    by freely changing unit intercepts. -/
theorem invariantShift (c γ z δ xb : ℝ) :
    (c-δ*z)+(γ+δ)*z+xb = c+γ*z+xb := by ring

/-- Zero conditional means given the full history imply the weaker
    projection restrictions for arbitrary functions of the history. -/
theorem fullHistory {H U : Type*} [Fintype H] [Fintype U]
    (q e : H → U → ℝ) (g : H → ℝ)
    (h : ∀ x, ∑ u, q x u*e x u = 0) :
    ∑ x, ∑ u, q x u*e x u*g x = 0 := by
  simp [← sum_mul,h]

/-- Uniform histories (--,-+,+-,++). The product is orthogonal even
    to each date separately but is determined by history. These
    moment restrictions do not exclude nonlinear dependence. -/
theorem productHistory :
    let x : Fin 4 → ℝ := ![-1,-1,1,1]
    let y : Fin 4 → ℝ := ![-1,1,-1,1]
    let c := fun i => x i*y i
    (∑ i, c i) = 0 ∧ (∑ i, x i*c i) = 0 ∧ (∑ i, y i*c i) = 0 ∧
      (∑ i, ((x i+y i)/2)*c i) = 0 ∧ (∑ i, c i*(x i*y i))/4 = 1 := by
  norm_num [Fin.sum_univ_succ]

/-- A zero mean-regressor coefficient alone cannot establish the
    separate date restrictions. Here c = x₁ - x₂. -/
theorem zeroContext :
    let x : Fin 4 → ℝ := ![-1,-1,1,1]
    let y : Fin 4 → ℝ := ![-1,1,-1,1]
    let c := fun i => x i-y i
    (∑ i, c i) = 0 ∧ (∑ i, (x i+y i)/2*c i) = 0 ∧
      (∑ i, x i*c i)/4 = 1 ∧ (∑ i, y i*c i)/4 = -1 := by
  norm_num [Fin.sum_univ_succ]

end TopicsLean.Panel
