import TopicsLean.Forest

namespace TopicsLean.Forest
open Finset
noncomputable section

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Covariance of X_t with the equally weighted firm mean of V2,
    variance of the mean, and their correlation. X has variance one. -/
theorem firmMean [Nonempty T] (t : T) (ρ : ℝ) (xy yy : T → T → ℝ)
    (cross : ∀ i j, xy i j = if i = j then ρ else 0)
    (own : ∀ i j, yy i j = if i = j then 1 else 0) :
    let n : ℝ := Fintype.card T
    let c := (∑ j, xy t j)/n
    let v := (∑ i, ∑ j, yy i j)/n^2
    c = ρ/n ∧ v = 1/n ∧ c / Real.sqrt v = ρ/Real.sqrt n := by
  intro n c v
  have hn : 0 < n := by unfold n; positivity
  have hc : c = ρ/n := by simp [c,cross]
  have hv : v = 1/n := by
    have a : (∑ i, ∑ j, yy i j) = n := by simp [own,n]
    unfold v
    rw [a]
    field_simp
    ring
  refine ⟨hc,hv,?_⟩
  rw [hc,hv,Real.sqrt_div (by norm_num),Real.sqrt_one]
  field_simp
  rw [mul_assoc,Real.mul_self_sqrt hn.le]

/-- Contribution of an omitted intercept to the baseline slope.
    The fixed precision matrix is I - d 11'. The row covariance
    with the omitted intercept uses all dates, including test rows. -/
theorem slopeShift (d c : ℝ) (hd : d ≠ 1) [Nonempty T] :
    let n : ℝ := Fintype.card T
    let P := fun i j : T => (if i = j then (1:ℝ) else 0) - d
    (∑ i, ∑ j, P i j*c)/(∑ i, P i i) = (1-n*d)*c/(1-d) := by
  intro n P
  have hn : 0 < n := by unfold n; positivity
  have z : 1-d ≠ 0 := sub_ne_zero.mpr hd.symm
  have row (i : T) : ∑ j, P i j*c = (1-n*d)*c := by
    rw [← sum_mul]
    simp [P,sum_sub_distrib,n]
  simp only [row,sum_const,card_univ,nsmul_eq_mul,P,if_true]
  change n*((1-n*d)*c)/(n*(1-d)) = _
  field_simp
  ring

theorem randomIntercept (n r c : ℝ) (hn : 1 ≤ n) (hr : 0 ≤ r) :
    let d := r/(1+n*r)
    (1-n*d)*c/(1-d) = c/(1+(n-1)*r) := by
  intro d
  have a : 0 < 1+(n-1)*r := by nlinarith
  have b : 0 < 1+n*r := by nlinarith
  have k : 1-d = (1+(n-1)*r)/(1+n*r) := by unfold d;field_simp;ring
  rw [k]
  unfold d
  field_simp

/-- Conditional expected squared loss for a fixed panel weight matrix.
    H is the mean residual, G the contrast residual, D the centered assignment.
    q integrates over assignments conditional on the retained dates. -/
theorem panelRisk {A : Type*} [Fintype A] (q : A → ℝ) (D : A → T → ℝ)
    (H G : T → ℝ) (P : T → T → ℝ) (p : ℝ)
    (total : ∑ a, q a = 1) (zero : ∀ i, ∑ a, q a*D a i = 0)
    (cov : ∀ i j, ∑ a, q a*D a i*D a j = if i=j then p*(1-p) else 0) :
    let R := fun a i => H i + D a i*G i
    (∑ a, q a * ∑ i, ∑ j, P i j*R a i*R a j) =
      (∑ i, ∑ j, P i j*H i*H j) + p*(1-p)*∑ i, P i i*G i^2 := by
  intro R
  have h (i j : T) : (∑ a, q a*(P i j*R a i*R a j)) =
      P i j*H i*H j + (if i=j then p*(1-p) else 0)*(P i j*G i*G j) := by
    have e (a : A) : q a*(P i j*R a i*R a j) =
        q a*(P i j*H i*H j) + q a*D a i*(P i j*G i*H j) +
        q a*D a j*(P i j*H i*G j) + q a*D a i*D a j*(P i j*G i*G j) := by
      dsimp [R];ring
    simp only [e,sum_add_distrib,← sum_mul,total,zero,cov,one_mul,zero_mul,add_zero]
  simp only [mul_sum]
  rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [h,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  ring

theorem recenter (a b u v x w p y : ℝ) :
    y-w*(u+v*x)-(a+b*x) =
      y-((a+p*u)+(b+p*v)*x)-(w-p)*(u+v*x) := by ring

theorem withinFailure :
    let w : Fin 2 → ℝ := ![0,1]
    let f : Fin 2 → ℝ := ![1,3]
    w 0*f 0-Panel.avg (fun i => w i*f i) ≠ (w 0-Panel.avg w)*f 0 := by
  norm_num [Panel.avg,Fin.sum_univ_succ]

end
end TopicsLean.Forest
