import TopicsLean.TobitScore
import TopicsLean.JointScore

open Finset Real Filter
open scoped Topology
namespace TopicsLean.Censor
noncomputable section

/-- Differentiate the two atom scores. Their mixed derivatives agree. -/
theorem atomJacobian {m l : ℝ → ℝ} {x a b : ℝ}
    (dm : HasDerivAt m a x) (dl : HasDerivAt l b x) :
    let u := fun t => normDose 0 (m t) (l t)
    let v := u x
    let s := exp (l x)
    let k := mills v+v*change v
    HasDerivAt (fun t => -mills (u t)/exp (l t))
      (a*change v/s^2+b*k/s) x ∧
    HasDerivAt (fun t => -(u t)*mills (u t))
      (a*k/s+b*v*k) x := by
  intro u v s k
  have h : HasDerivAt u (-a/s-v*b) x := innovation 0 dm dl
  have i : HasDerivAt (fun t => mills (u t)) (change v * (-a/s-v*b)) x :=
    (rate v).1.comp_of_eq x h rfl
  change HasDerivAt l b x at dl
  have e : HasDerivAt (fun t => exp (l t)) (s*b) x := dl.exp
  have p : 0 < s := exp_pos _
  constructor
  · convert i.neg.div e p.ne' using 1
    dsimp only [k,v,s] at *
    field_simp
    ring
  · convert h.neg.mul i using 1
    dsimp only [k,v,s] at *
    field_simp
    ring

theorem positiveJacobian {m l : ℝ → ℝ} {x a b : ℝ} (y : ℝ)
    (dm : HasDerivAt m a x) (dl : HasDerivAt l b x) :
    let u := fun t => normDose y (m t) (l t)
    let s := exp (l x)
    HasDerivAt (fun t => u t/exp (l t))
      (-a/s^2-2*b*u x/s) x ∧
    HasDerivAt (fun t => (u t)^2-1)
      (-2*a*u x/s-2*b*(u x)^2) x := by
  intro u s
  have h : HasDerivAt u (-a/s-u x*b) x := innovation y dm dl
  constructor
  · convert h.div dl.exp (exp_pos _).ne' using 1
    dsimp only [s]
    field_simp
    ring
  · convert (h.pow 2).sub_const 1 using 1
    ring

/-- Directional derivative of one second-stage normal equation.
    q is the column tested, b the coefficient of the generated column,
    f the remaining fitted index. Apply to fixed and moving columns. -/
theorem normal {I : Type*} [Fintype I] (q r f : I → ℝ → ℝ) (b : ℝ → ℝ)
    (dq dr df y v : I → ℝ) (db : ℝ)
    (hq : ∀ i, HasDerivAt (q i) (dq i) 0)
    (hr : ∀ i, HasDerivAt (r i) (dr i) 0)
    (hf : ∀ i, HasDerivAt (f i) (df i) 0)
    (hb : HasDerivAt b db 0)
    (eq : ∀ᶠ t in 𝓝 (0:ℝ), ∑ i, (1+t*v i)*q i t*(y i-f i t-b t*r i t) = 0) :
    (∑ i, q i 0*(df i+db*r i 0)) =
    ∑ i, ((v i*q i 0 + dq i)*(y i-f i 0-b 0*r i 0)-q i 0*b 0*dr i) := by
  have der := HasDerivAt.sum (u:=univ) fun i _ =>
    (((((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add 1).mul (hq i))).mul
      (((hf i).const_sub (y i)).sub (hb.mul (hr i)))
  have h := der.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq eq)
  symm
  rw [← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro i _
  ring

/-- Replacing R by R-Xπ is invertible on indices. -/
theorem residualized {J : Type*} [Fintype J] (x c p : J → ℝ) (b d r t : ℝ) :
    b*t+(∑ j, x j*c j)+d*r =
    b*t+(∑ j, x j*(c j+d*p j))+d*(r-∑ j, x j*p j) := by
  simp only [mul_add,sum_add_distrib,mul_left_comm (x _) d,← mul_sum]
  ring

end
end TopicsLean.Censor
