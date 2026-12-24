import Mathlib

namespace TopicsLean.Rule
open Finset Real

variable {I : Type*} [Fintype I]

noncomputable def value (q baseline gain rule : I → ℝ) (c : ℝ) :=
  ∑ i, q i*(baseline i+rule i*(gain i-c))

theorem split (q u v d : I → ℝ) (c : ℝ) :
    (∑ i, q i*((1-d i)*v i+d i*(u i-c))) =
      value q v (fun i => u i-v i) d c := by
  exact sum_congr rfl (fun _ _ => by ring)

/-- At an exact tie either action is optimal. Regret weights errors
    by the magnitude of the conditional net gain. -/
theorem regret (q b τ d : I → ℝ) (c : ℝ)
    (binary : ∀ i, d i=0 ∨ d i=1) :
    let opt := fun i => if c < τ i then (1:ℝ) else 0
    value q b τ opt c-value q b τ d c =
      ∑ i, q i*|τ i-c| * |opt i-d i| := by
  intro opt
  unfold value
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold opt
  by_cases h : c < τ i
  · rw [if_pos h,abs_of_pos (sub_pos.mpr h)]
    rcases binary i with h|h <;> rw [h] <;> norm_num; ring
  · rw [if_neg h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
    rcases binary i with h|h <;> rw [h] <;> norm_num; ring

theorem optimal (q b τ d : I → ℝ) (c : ℝ)
    (mass : ∀ i, 0 ≤ q i) (binary : ∀ i, d i=0 ∨ d i=1) :
    value q b τ d c ≤ value q b τ (fun i => if c < τ i then 1 else 0) c := by
  apply sub_nonneg.mp
  rw [regret q b τ d c binary]
  exact sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (mass i) (abs_nonneg _)) (abs_nonneg _))

/-- For a fixed policy, conditional expected matching reward divided
    by matching probability. p is the true treatment probability. -/
theorem matchIPW (p u v d : ℝ) (hp : 0 < p) (hq : p < 1) (hd : d=0 ∨ d=1) :
    (d*p*u+(1-d)*(1-p)*v)/(d*p+(1-d)*(1-p)) = v+d*(u-v) := by
  rcases hd with h|h <;> rw [h] <;> simp <;> field_simp [(sub_pos.mpr hq).ne']

theorem augmented (p e u v a b d c : ℝ) (he : 0 < e) (hf : e < 1) :
    (1-d)*(b+(1-p)*(v-b)/(1-e))+d*(a+p*(u-a)/e-c) - (v+d*(u-v-c)) =
      (e-p)*(d*(a-u)/e-(1-d)*(b-v)/(1-e)) := by
  field_simp [(sub_pos.mpr hf).ne']
  ring

theorem centered (q s₀ s₁ d : I → ℝ) (c : ℝ) :
    (∑ i, q i*(2*d i-1)*(s₁ i-s₀ i-c)) =
      2*value q s₀ (fun i => s₁ i-s₀ i) d c - ∑ i, q i*(s₁ i+s₀ i-c) := by
  unfold value
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

/-- For the best in-class rule g and estimated rule d, separate
    approximation and estimation. A uniform objective bound controls
    the second term even if the maximizing rule is data dependent. -/
theorem search {D : Type*} (v s : D → ℝ) (opt g d : D) (r : ℝ)
    (uniform : ∀ a, |s a-v a| ≤ r) (choose : s g ≤ s d) :
    v opt-v d ≤ v opt-v g+2*r := by
  linarith [(abs_le.mp (uniform g)).1,(abs_le.mp (uniform d)).2]

theorem boundary (x y : ℝ) :
    0 < 1/(1+exp ((x+y)/2))-1/2 ↔ x+y<0 := by
  rw [sub_pos,lt_div_iff₀ (by positivity),← div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)
    (a:=x+y) (b:=0),zero_div,← exp_lt_exp (x:=(x+y)/2) (y:=0),exp_zero]
  constructor <;> intro h <;> linarith

/-- Freeze the remaining features. A finite axis tree then has
    only X1 or X2 tests, since all other tests have fixed branches. -/
inductive Tree
| leaf (a : Bool)
| first (c : ℝ) (l r : Tree)
| second (c : ℝ) (l r : Tree)

noncomputable def run : Tree → ℝ → ℝ → Bool
| .leaf a, _, _ => a
| .first c l r, x, y => if x ≤ c then run l x y else run r x y
| .second c l r, x, y => if y ≤ c then run l x y else run r x y

theorem stable (t : Tree) : ∃ b : ℝ, ∀ x z y : ℝ, b < x → b < z → run t x y = run t z y := by
  induction t with
  | leaf a => exact ⟨0,fun _ _ _ _ _ => rfl⟩
  | first c l r _ hr =>
    obtain ⟨b,h⟩ := hr
    refine ⟨max b c,?_⟩
    intro x z y hx hz
    rw [max_lt_iff] at hx hz
    simpa only [run,if_neg (not_le.mpr hx.2),if_neg (not_le.mpr hz.2)] using h x z y hx.1 hz.1
  | second c l r hl hr =>
    obtain ⟨a,h⟩ := hl
    obtain ⟨b,k⟩ := hr
    refine ⟨max a b,?_⟩
    intro x z y hx hz
    rw [max_lt_iff] at hx hz
    simp only [run,h x z y hx.1 hz.1,k x z y hx.2 hz.2]

theorem diagonal (t : Tree) : ¬ ∀ x y, run t x y = true ↔ x+y < 0 := by
  intro hyp
  obtain ⟨b,h⟩ := stable t
  have a := (hyp (b+1) (-b-2)).mpr (by linarith)
  rw [h (b+1) (b+3) _ (by linarith) (by linarith)] at a
  linarith [(hyp _ _).mp a]

end TopicsLean.Rule
