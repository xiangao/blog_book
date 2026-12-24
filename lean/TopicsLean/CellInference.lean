import TopicsLean.CellFit

namespace TopicsLean.CellInference
open CellFit Finset
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]

/-- Chapter 1. For a fixed design, the row weights for a contrast
    of cell means. Cell counts are totals under unit weights. -/
noncomputable def coeff (g : I → G) (v : G → ℝ) (i : I) :=
  v (g i) / total g (fun _ => 1) (g i)

theorem linear (g : I → G) (v : G → ℝ) (y : I → ℝ) :
    ∑ c, v c * avg g (fun _ => 1) y c = ∑ i, coeff g v i * y i := by
  calc
    _ = ∑ c, total g y c * (v c / total g (fun _ => 1) c) := by
      apply sum_congr rfl
      intro c _
      simp only [avg,one_mul]
      ring
    _ = _ := by
      rw [← partition g y (fun c => v c / total g (fun _ => 1) c)]
      simp [coeff,mul_comm]

/-- Fixed potential responses, arbitrary assignment law over the sample
    space. The mean condition is made only within the two relevant cells. -/
theorem conditionalEffect (g : I → Cell) (w y : I → ℝ) (u : Bool) (m₀ m₁ : ℝ)
    (mass : ∀ d, 0 < total g w (u,d))
    (h₀ : total g (fun i => w i*y i) (u,false) = total g w (u,false)*m₀)
    (h₁ : total g (fun i => w i*y i) (u,true) = total g w (u,true)*m₁) :
    avg g w y (u,true) - avg g w y (u,false) = m₁-m₀ := by
  rw [avg,avg,h₀,h₁,mul_div_cancel_left₀ _ (mass false).ne',
    mul_div_cancel_left₀ _ (mass true).ne']

/-- If the assignment moment conditions fail, the bias of the
    difference of contrasts is the difference of the two group biases. -/
theorem bias (m u : Cell → ℝ) : gap m - gap u = gap (m-u) := by
  simp only [gap,Pi.sub_apply]
  ring

/-- Before/after by treated group, with the sole exposed cell the
    treated group after treatment. No anticipation and consistency
    give the other three equalities. Parallel trends concerns u. -/
theorem parallelTrends (m u : Cell → ℝ)
    (baseline : m (true,false) = u (true,false))
    (ctrl : ∀ t, m (false,t) = u (false,t)) :
    gap m = m (true,true)-u (true,true) ↔
    u (true,true)-u (true,false) = u (false,true)-u (false,false) := by
  simp only [gap,baseline,ctrl]
  constructor <;> intro <;> linarith

def signs (c : Cell) : ℝ := if c.1 = c.2 then 1 else -1

theorem signed (m : Cell → ℝ) : gap m = ∑ c, signs c * m c := by
  simp [gap,Fintype.sum_prod_type,Fintype.sum_bool,signs]
  ring

theorem noise (g : I → Cell) (y : I → ℝ) (a b c d : ℝ)
    (full : Function.Surjective g)
    (fit : Centering.minimizes (fun i => bit (g i).1) (fun i => bit (g i).2) y a b c d) :
    d = ∑ i, coeff g signs i * y i := by
  rw [identified g y a b c d full fit,signed,linear]

/-- Diagonal covariance estimates for an arbitrary contrast. For HC1,
    v is the contrast on cell means, e contains the regression residuals
    and k = n/(n-rank). -/
theorem diagonal (g : I → G) (v : G → ℝ) (e : I → ℝ) (k : ℝ) :
    k * ∑ i, (coeff g v i * e i)^2 =
      k * ∑ c, total g (fun i => e i^2) c * (v c / total g (fun _ => 1) c)^2 := by
  rw [← partition g (fun i => e i^2) (fun c => (v c / total g (fun _ => 1) c)^2)]
  simp [coeff,mul_pow,mul_comm]

theorem hc1 (g : I → Cell) (e : I → ℝ) (n : ℝ) :
    n/(n-4) * ∑ i, (coeff g signs i * e i)^2 =
    n/(n-4) * ∑ c, total g (fun i => e i^2) c / (total g (fun _ => 1) c)^2 := by
  rw [diagonal]
  congr 1
  apply sum_congr rfl
  intro c _
  unfold signs
  split <;> ring

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In centered L² the inner product is covariance. Orthogonality across
    rows is a hypothesis, distinct from the empirical HC1 identity. -/
theorem sampling (a b : I → ℝ) (e : I → H)
    (h : ∀ i j, i ≠ j → ⟪e i,e j⟫ = 0) :
    ⟪∑ i, a i • e i, ∑ i, b i • e i⟫ = ∑ i, a i * b i * ⟪e i,e i⟫ := by
  rw [sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum,sum_eq_single i]
  · simp only [real_inner_smul_left,real_inner_smul_right,mul_assoc]
    ring
  · intro j _ hj
    simp [real_inner_smul_left,real_inner_smul_right,h i j hj.symm]
  · simp

theorem disjoint (a b : I → ℝ) (e : I → H)
    (h : ∀ i j, i ≠ j → ⟪e i,e j⟫ = 0) (hd : ∀ i, a i * b i = 0) :
    ⟪∑ i, a i • e i, ∑ i, b i • e i⟫ = 0 := by
  simp [sampling a b e h, hd]

theorem larger (v : Cell → ℝ) (h : ∀ i, 0 < v i) (i j : Cell) (ne : i ≠ j) :
    v i + v j < ∑ k, (signs k)^2 * v k := by
  have hh (k : Cell) : (signs k)^2 = 1 := by unfold signs; split <;> norm_num
  simp_rw [hh,one_mul]
  have proper : ({i,j} : Finset Cell) ⊂ univ := by
    apply ssubset_univ_iff.mpr
    intro he
    have hc := congrArg Finset.card he
    simp [ne,Cell] at hc
  rw [← sum_pair ne]
  rw [← sum_sdiff proper.1]
  exact lt_add_of_pos_left _ (sum_pos (fun x _ => h x) (sdiff_nonempty.mpr proper.2))

end TopicsLean.CellInference
