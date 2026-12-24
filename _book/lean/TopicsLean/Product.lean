import TopicsLean.Centering

namespace TopicsLean.Product
open Finset Centering Interactions
variable {I : Type*} [Fintype I]

/-- Chapter 1, lines 56–62. If the product is in the span of the
    other columns, every value of d occurs at a least-squares minimum. -/
theorem aliased (x y z : I → ℝ) (a b c d : ℝ)
    (fit : minimizes x y z a b c d) (proj : partialProduct x y (fun _ => 0))
    (D : ℝ) : ∃ A B C, minimizes x y z A B C D := by
  obtain ⟨u,v,w,h⟩ := proj.1
  refine ⟨a+(d-D)*u,b+(d-D)*v,c+(d-D)*w,?_⟩
  have eq (i : I) :
      index (a+(d-D)*u) (b+(d-D)*v) (c+(d-D)*w) D (x i) (y i) =
        index a b c d (x i) (y i) := by
    unfold index
    linear_combination (d-D) * h i
  intro A B C D'
  simpa only [loss,eq] using fit A B C D'

theorem uniqueIff (x y z r : I → ℝ) (a b c d : ℝ)
    (fit : minimizes x y z a b c d) (proj : partialProduct x y r) :
    (∀ A B C D, minimizes x y z A B C D → D=d) ↔ 0 < ∑ i, r i^2 := by
  constructor
  · intro h
    by_contra! he
    have zero : r = (fun _ => 0) := by
      funext i
      have step := single_le_sum (s := univ) (f := fun j => r j ^ 2)
        (fun j _ => sq_nonneg (r j)) (mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (le_trans step he) (sq_nonneg _))
    rw [zero] at proj
    obtain ⟨A,B,C,h'⟩ := aliased x y z a b c d fit proj (d+1)
    linarith [h A B C (d+1) h']
  · intro rank A B C D fit'
    exact (leastSquaresCoef x y z r A B C D proj rank fit').trans
      (leastSquaresCoef x y z r a b c d proj rank fit).symm

/-- Any two minimizing fits agree pointwise, including with collinear
    regressors. The midpoint is itself in the prediction space. -/
theorem predictions (x y z : I → ℝ) (a b c d A B C D : ℝ)
    (h : minimizes x y z a b c d) (k : minimizes x y z A B C D) (i : I) :
    index a b c d (x i) (y i) = index A B C D (x i) (y i) := by
  let p := fun j => index a b c d (x j) (y j) - index A B C D (x j) (y j)
  have id : (∑ j, p j^2) = 2 * loss x y z a b c d + 2 * loss x y z A B C D -
      4 * loss x y z ((a+A)/2) ((b+B)/2) ((c+C)/2) ((d+D)/2) := by
    simp only [loss,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [p,index]
    ring
  have step : p i^2 ≤ ∑ j, p j^2 :=
    single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have bound : p i^2 ≤ 0 := by
    linarith [h ((a+A)/2) ((b+B)/2) ((c+C)/2) ((d+D)/2),
              k ((a+A)/2) ((b+B)/2) ((c+C)/2) ((d+D)/2)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm bound (sq_nonneg _)))

theorem fitInvariant (x y z : I → ℝ) (a b c d A B C D u v : ℝ)
    (h : minimizes x y z a b c d)
    (k : minimizes (fun i => x i-u) (fun i => y i-v) z A B C D) :
    ∀ i, index a b c d (x i) (y i) = index A B C D (x i-u) (y i-v) := by
  intro i
  simpa only [recenter] using predictions _ _ _ _ _ _ _ _ _ _ _
    ((centeredFit x y z a b c d u v).mp h) k i

theorem rSquared (x y z : I → ℝ) (a b c d A B C D u v tss : ℝ)
    (h : minimizes x y z a b c d)
    (k : minimizes (fun i => x i-u) (fun i => y i-v) z A B C D) :
    1 - loss x y z a b c d / tss =
      1 - loss (fun i => x i-u) (fun i => y i-v) z A B C D / tss := by
  simp only [loss,fitInvariant x y z a b c d A B C D u v h k]

/-- A fixed-design error identity. This needs no distributional
    assumptions. It is the starting point for actual sampling variance. -/
theorem error (x y z r : I → ℝ) (a b c d A B C D : ℝ)
    (h : partialProduct x y r) (rank : 0 < ∑ i, r i ^ 2)
    (fit : minimizes x y z a b c d) :
    d-D = (∑ i, r i*(z i - index A B C D (x i) (y i))) / ∑ i, r i^2 := by
  have exactFit := interactionCoef x y (fun i => index A B C D (x i) (y i)) r
    A B C D h rank.ne' (by simp)
  rw [leastSquaresCoef x y z r a b c d h rank fit]
  conv_lhs => rhs; rw [exactFit]
  simp only [mul_sub,sum_sub_distrib,sub_div]

open scoped RealInnerProductSpace
theorem covariance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : I → ℝ) (e : I → H) :
    let u := (∑ i, r i^2)⁻¹ • (∑ i, r i • e i)
    ⟪u,u⟫ = variance r (fun i j => ⟪e i,e j⟫) := by
  dsimp
  rw [real_inner_smul_left,real_inner_smul_right]
  unfold variance
  rw [← mul_assoc,← sq,inv_pow,← div_eq_inv_mul]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [real_inner_comm (e j) (e i)]
  ring

omit [Fintype I] in
theorem premium (a b c d x u : ℝ) :
    index a b c d 1 (x-u) - index a b c d 0 (x-u) = b + d*(x-u) := by
  unfold index
  ring

/-- Unnormalised cross products after subtracting means. -/
noncomputable def cross (x y : Fin 4 → ℝ) :=
  4 * ∑ i, x i*y i - (∑ i, x i)*(∑ i, y i)

noncomputable def corrSq (x y : Fin 4 → ℝ) :=
  cross x y ^ 2 / (cross x x * cross y y)

theorem increase :
    let x : Fin 4 → ℝ := ![-2,-1,1,2]
    let y : Fin 4 → ℝ := ![-6,10,0,-4]
    (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
    corrSq x (fun i => x i * (y i + 3)) < corrSq x (fun i => x i*y i) := by
  norm_num [corrSq,cross,Fin.sum_univ_succ]

theorem decrease :
    let x : Fin 4 → ℝ := ![-2,-1,1,2]
    let y : Fin 4 → ℝ := ![-2,1,-1,2]
    (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
    corrSq x (fun i => x i * y i) < corrSq x (fun i => x i*(y i+1)) := by
  norm_num [corrSq,cross,Fin.sum_univ_succ]

end TopicsLean.Product
