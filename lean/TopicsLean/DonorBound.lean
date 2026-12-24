import TopicsLean.SyntheticFit

namespace TopicsLean.Placebo
open Finset
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def grad (d : J → I → ℝ) (v : J → ℝ) (w : I → ℝ) (i : I) :=
  ∑ j, 2*v j*(∑ h, w h*d j h)*d j i

theorem dotGrad (d : J → I → ℝ) (v : J → ℝ) (w u : I → ℝ) :
    (∑ i, u i*grad d v w i) =
      ∑ j, 2*v j*(∑ h, w h*d j h)*(∑ i, u i*d j i) := by
  simp only [grad,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

/-- Tangent bound for any reported feasible fit at fixed predictor weights. -/
theorem tangentLoss (d : J → I → ℝ) (v : J → ℝ) (w u : I → ℝ)
    (hv : ∀ j, 0 ≤ v j) :
    loss d v w - loss d v u ≤ (∑ i, w i*grad d v w i)-(∑ i, u i*grad d v w i) := by
  rw [dotGrad,dotGrad,← sum_sub_distrib]
  unfold loss
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  nlinarith only [mul_nonneg (hv j)
    (sq_nonneg ((∑ i, w i * d j i)-(∑ i, u i * d j i)))]

theorem innerGap (d : J → I → ℝ) (v : J → ℝ) (w u : I → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hu : u ∈ stdSimplex ℝ I) (m : ℝ)
    (lower : ∀ i, m ≤ grad d v w i) :
    loss d v w - loss d v u ≤ (∑ i, w i*grad d v w i)-m := by
  apply (tangentLoss d v w u hv).trans
  apply sub_le_sub_left
  calc
    m = ∑ i, u i*m := by rw [← sum_mul,hu.2,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lower i) (hu.1 i)

/-- A post-period perturbation of the treated state enters a placebo
    gap with the negative of that state's donor weight. -/
theorem donorExposure [DecidableEq I] (w y : I → ℝ) (k : I) (a δ : ℝ) :
    (a-∑ i, w i*(y i + if i=k then δ else 0)) - (a-∑ i, w i*y i) = -w k*δ := by
  simp [mul_add,sum_add_distrib,mul_ite]

/-- The same full set of minimizers survives a change to unused outcomes.
    The final selection also requires a common tie rule. -/
theorem validation {T : Type*} [Fintype T] (S : Finset T)
    (y z : T → ℝ) (a b : T → I → ℝ)
    (hy : ∀ t ∈ S, y t = z t) (ha : ∀ t ∈ S, ∀ i, a t i = b t i)
    (w u : I → ℝ) :
    let err := fun (f : T → ℝ) (g : T → I → ℝ) (v : I → ℝ) =>
      ∑ t ∈ S, (f t - ∑ i, v i*g t i)^2
    err y a w ≤ err y a u ↔ err z b w ≤ err z b u := by
  intro err
  have e (v : I → ℝ) : err y a v = err z b v := by
    apply sum_congr rfl
    intro t ht
    simp [hy t ht,ha t ht]
  rw [e,e]

theorem tiesMatter (post₁ post₂ : ℝ) :
    let d : Unit → Bool → ℝ := fun _ _ => 0
    let y := fun i : Bool => if i then post₁ else post₂
    let w := fun i : Bool => if i then (1:ℝ) else 0
    let u := fun i : Bool => if i then (0:ℝ) else 1
    w ∈ stdSimplex ℝ Bool ∧ u ∈ stdSimplex ℝ Bool ∧
    loss d (fun _ => 1) w = loss d (fun _ => 1) u ∧
    (∑ i, w i*y i) - (∑ i, u i*y i) = post₁-post₂ := by
  simp [stdSimplex,loss,Fintype.sum_bool]

end
end TopicsLean.Placebo
