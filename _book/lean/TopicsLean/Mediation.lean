import Mathlib

namespace TopicsLean.Mediation
open Finset

/-- Chapter 46. Within a baseline stratum, the joint mass and the
    outcome-weighted mass at a treatment and mediator level. -/
theorem controlled (e g q : ℝ) (he : 0 < e) (hg : 0 < g) :
    e*g*q/(e*g) = q := by field_simp

theorem remainder (e g p k q m : ℝ) (hp : 0 < p) (hk : 0 < k) :
    m + e*g*(q-m)/(p*k) - q = (1-e*g/(p*k))*(m-q) := by
  field_simp
  ring

theorem decompose (t b c : ℝ) : (t-b)+(b-c) = t-c := by ring

variable {Z M : Type*} [Fintype Z] [Fintype M]

/-- The intervention draws the mediator independently of the recipient's
    post-treatment confounder, conditional on baseline. -/
noncomputable def draw (p : Z → ℝ) (r : M → ℝ) (q : Z → M → ℝ) :=
  ∑ z, ∑ m, p z * r m * q z m

theorem identify (p : Z → ℝ) (r : M → ℝ) (k q : Z → M → ℝ)
    (support : ∀ z m, p z * r m ≠ 0 → k z m ≠ 0) :
    ∑ z, ∑ m, p z * k z m * (r m / k z m) * q z m = draw p r q := by
  unfold draw
  refine sum_congr rfl fun z _ => sum_congr rfl fun m _ => ?_
  by_cases h : p z * r m = 0
  · rcases mul_eq_zero.mp h with h|h <;> simp [h]
  · field_simp [support z m h]
    ring

theorem gap (p : Z → ℝ) (r : M → ℝ) (k q : Z → M → ℝ) :
    (∑ z, ∑ m, p z * k z m * q z m) - draw p r q =
    ∑ z, ∑ m, p z * (k z m - r m) * q z m := by
  unfold draw
  simp_rw [mul_sub,sub_mul,sum_sub_distrib]

/-- With no interaction between z and m on the mean scale, the
    same-arm dependence correction vanishes for matched margins. -/
theorem additive (p : Z → ℝ) (r : M → ℝ) (k : Z → M → ℝ)
    (a : Z → ℝ) (b : M → ℝ)
    (hp : ∑ z, p z = 1) (hr : ∑ m, r m = 1)
    (hk : ∀ z, ∑ m, k z m = 1)
    (hm : ∀ m, ∑ z, p z * k z m = r m) :
    (∑ z, ∑ m, p z * k z m * (a z + b m)) = draw p r (fun z m => a z + b m) := by
  unfold draw
  simp_rw [mul_add, sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro z _
    rw [← sum_mul,← sum_mul,← mul_sum,← mul_sum,hk,hr]
  · rw [sum_comm,sum_comm (s := (univ : Finset Z))]
    apply sum_congr rfl
    intro m _
    rw [← sum_mul,← sum_mul,hm,← sum_mul,hp,one_mul]

/-- Independent coupling across worlds. For binary M, event-weighted
    potential responses identify the nested mean under factorization. -/
theorem crossWorld {I : Type*} [Fintype I] (p d y₀ y₁ : I → ℝ) (r : ℝ)
    (h₀ : ∑ i, p i*d i*y₀ i = r * ∑ i, p i*y₀ i)
    (h₁ : ∑ i, p i*d i*y₁ i = r * ∑ i, p i*y₁ i) :
    ∑ i, p i*((1-d i)*y₀ i+d i*y₁ i) =
    (1-r)*(∑ i, p i*y₀ i) + r*(∑ i, p i*y₁ i) := by
  simp_rw [mul_add, sub_mul, one_mul, mul_sub, ← mul_assoc, sum_add_distrib, sum_sub_distrib]
  rw [h₀,h₁]

/-- Two equally weighted types. Only the first changes mediator and
    only the second responds to it. The randomized indirect effect is 1/4. -/
def change (u : Bool) : ℝ := if u then 1 else 0
def response (u : Bool) : ℝ := if u then 0 else 1

theorem sharpNull :
    (∀ u, change u * response u = 0) ∧
    ((∑ u, change u)/2)*((∑ u, response u)/2) = 1/4 := by
  constructor
  · intro u
    cases u <;> norm_num [change,response]
  · norm_num [change,response,Fintype.sum_bool]

/-- Randomize treatment. Let Z(0) be a fair bit. Z(1) is either the same
    or the opposite bit. The mediator copies Z with probability 3/4.
    Y is the match indicator between Z and the mediator. -/
def post (flip a u : Bool) := if flip && a then !u else u

noncomputable def copyProb (z m : Bool) : ℝ := if m = z then 3/4 else 1/4

noncomputable def observed (flip a z m y : Bool) : ℝ :=
  ∑ u : Bool, if post flip a u = z ∧ (z == m) = y then copyProb z m / 2 else 0

noncomputable def nested (flip : Bool) : ℝ :=
  ∑ u : Bool, copyProb (post flip false u) (post flip true u) / 2

theorem sameData (a z m y : Bool) :
    observed true a z m y = observed false a z m y := by
  cases a <;> cases z <;> cases m <;> cases y <;>
    norm_num [observed,post,copyProb,Fintype.sum_bool]

theorem differentNested :
    nested false = 3/4 ∧ nested true = 1/4 ∧ ∀ z m, 0 < copyProb z m := by
  refine ⟨?_,?_,?_⟩
  · norm_num [nested,copyProb,post,Fintype.sum_bool]
  · norm_num [nested,copyProb,post,Fintype.sum_bool]
  · intro z m
    unfold copyProb
    split <;> norm_num

end TopicsLean.Mediation
