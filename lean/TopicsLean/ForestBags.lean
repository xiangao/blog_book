import TopicsLean.ForestLocal
import TopicsLean.WageInfluence

namespace TopicsLean.Forest
open Finset
noncomputable section

open WageInfluence

/-- Derivative toward one leaf, after averaging the moments. -/
theorem leafDerivative (y w c v Y W C V : ℝ) (h : w^2 < v) :
    let b := localSlope y w c v
    let a := y-b*w
    HasDerivAt (fun s => localSlope (path y Y s) (path w W s) (path c C s) (path v V s))
      ((C-b*V-a*W-w*(Y-b*W-a))/(v-w^2)) 0 := by
  intro b a
  have d (u t : ℝ) : HasDerivAt (path u t) (t-u) 0 := by
    unfold path
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (t-u)).const_add u)
  have nd := (d c C).sub ((d y Y).mul (d w W))
  have dd := (d v V).sub ((d w W).pow 2)
  have e := nd.div dd (by simpa [path] using (sub_pos.mpr h).ne')
  unfold a b localSlope
  convert e using 1
  simp [path]
  field_simp [(sub_pos.mpr h).ne']
  ring

/-- With pairs of trees the simple correction is a mean cross product. -/
theorem pairs {I : Type*} [Fintype I] (p u v : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    let B := ∑ i, p i*((u i+v i)/2)^2
    let T := ∑ i, p i*((u i)^2+(v i)^2)/2
    T-B = (∑ i, p i*((u i-v i)/2)^2) ∧ B ≤ T ∧
    B-(T-B) = ∑ i, p i*u i*v i := by
  intro B T
  have e : T-B = ∑ i, p i*((u i-v i)/2)^2 := by
    unfold T B
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨e,sub_nonneg.mp (e.symm ▸ sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))),?_⟩
  rw [e]
  unfold B
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem negativePair (x : ℝ) (ne : x ≠ 0) :
    ((x + -x)/2)^2-((x - -x)/2)^2 < 0 := by nlinarith [sq_pos_of_ne_zero ne]

end
end TopicsLean.Forest
