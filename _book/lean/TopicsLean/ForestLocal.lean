import TopicsLean.Forest

namespace TopicsLean.Forest
open Finset
noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B]

/-- Averages of normalized leaf moments are moments with forest weights. -/
theorem aggregate (u : B → I → ℝ) (q : B → ℝ) (f : I → ℝ)
    (total : ∑ b, q b = 1) (leaf : ∀ b, ∑ i, u b i = 1) :
    let w := fun i => ∑ b, q b * u b i
    (∑ i, w i) = 1 ∧ (∑ b, q b * ∑ i, u b i * f i) = ∑ i, w i*f i := by
  intro w
  constructor
  · unfold w
    rw [sum_comm]
    simp [← mul_sum,leaf,total]
  · simp only [w,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]

theorem spread (p x : I → ℝ) (mass : ∑ i, p i = 1)
    (pos : ∀ i, 0 ≤ p i) (i j : I) (hi : 0 < p i) (hj : 0 < p j) (diff : x i ≠ x j) :
    (∑ i, p i*x i)^2 < ∑ i, p i*x i^2 := by
  let m := ∑ i, p i*x i
  have e (i : I) : p i*(x i-m)^2 = p i*x i^2 - p i*x i*(2*m) + p i*m^2 := by ring
  have h : 0 < ∑ i, p i*(x i-m)^2 := by
    apply sum_pos' (fun a _ => mul_nonneg (pos a) (sq_nonneg _))
    by_cases a : x i = m
    · exact ⟨j,mem_univ _,mul_pos hj (sq_pos_of_ne_zero (sub_ne_zero.mpr (a ▸ diff.symm : x j ≠ m)))⟩
    · exact ⟨i,mem_univ _,mul_pos hi (sq_pos_of_ne_zero (sub_ne_zero.mpr a))⟩
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul,mass] at h
  unfold m at h
  linarith

def localSlope (y w c v : ℝ) := (c-y*w)/(v-w^2)

/-- y,w,c,v are the weighted means of residual Y, residual W, YW and WW. -/
theorem normalEquations (y w c v a b : ℝ) (h : w^2 < v) :
    y-a-b*w = 0 ∧ c-a*w-b*v = 0 ↔ a = y-b*w ∧ b = localSlope y w c v := by
  unfold localSlope
  rw [eq_div_iff (sub_pos.mpr h).ne']
  constructor
  · rintro ⟨u,t⟩
    exact ⟨by linarith,by linarith [congrArg (fun z => z*w) u]⟩
  · rintro ⟨rfl,t⟩
    constructor <;> linarith

/-- Every row has effect one, with opposite baseline errors. -/
theorem beyondEffects :
    let w₀ : ℝ := -1/2
    let w₁ : ℝ := 1/2
    let y₀ := w₀-1
    let y₁ := w₁+1
    localSlope ((y₀+y₁)/2) ((w₀+w₁)/2) ((y₀*w₀+y₁*w₁)/2) ((w₀^2+w₁^2)/2) = 3 := by
  norm_num [localSlope]

omit [Fintype I] in
/-- Fix other predictors. A leaf depends only on the results of finitely
    many threshold tests. Any downstream function has the same property. -/
theorem flatTail (cut : I → ℝ) (predict : (I → Prop) → ℝ) (x y : ℝ)
    (hx : ∀ i, cut i < x) (hy : ∀ i, cut i < y) :
    predict (fun i => x ≤ cut i) = predict (fun i => y ≤ cut i) := by
  congr 1
  funext i
  simp [not_le.mpr (hx i),not_le.mpr (hy i)]

end
end TopicsLean.Forest
