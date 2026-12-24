import TopicsLean.Placebo

namespace TopicsLean.Placebo
open Finset
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- For each predictor, d gives the treated-minus-donor differences
    divided by the scale for that predictor. -/
def loss (d : J → I → ℝ) (v : J → ℝ) (w : I → ℝ) :=
  ∑ j, v j * (∑ i, w i * d j i)^2

theorem standardize (w : I → ℝ) (x : I → ℝ) (a s : ℝ) (hw : w ∈ stdSimplex ℝ I) :
    (∑ i, w i*((a-x i)/s)) = (a-∑ i, w i*x i)/s := by
  simp only [← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul]

theorem lossCont (d : J → I → ℝ) :
    Continuous (fun p : (J → ℝ) × (I → ℝ) => loss d p.1 p.2) := by
  unfold loss
  fun_prop

def solutions (d : J → I → ℝ) : Set ((J → ℝ) × (I → ℝ)) :=
  (stdSimplex ℝ J ×ˢ stdSimplex ℝ I) ∩
    ⋂ u ∈ stdSimplex ℝ I, {p | loss d p.1 p.2 ≤ loss d p.1 u}

theorem compactSolutions (d : J → I → ℝ) : IsCompact (solutions d) := by
  apply ((isCompact_stdSimplex J).prod (isCompact_stdSimplex I)).inter_right
  apply isClosed_iInter
  intro u
  apply isClosed_iInter
  intro _
  apply isClosed_le (lossCont d)
  unfold loss
  fun_prop

theorem inner [Nonempty I] (d : J → I → ℝ) (v : J → ℝ) (h : v ∈ stdSimplex ℝ J) :
    ∃ w, (v,w) ∈ solutions d := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨w,hw,hmin⟩ := (isCompact_stdSimplex I).exists_isMinOn
    ⟨_,single_mem_stdSimplex ℝ i⟩
    (show ContinuousOn (loss d v) _ from (by unfold loss;fun_prop))
  exact ⟨w,⟨h,hw⟩,Set.mem_iInter₂.mpr fun u hu => hmin hu⟩

/-- The outer minimization allows the validation loss to break ties
    between inner solutions. No unique choice of weights is assumed. -/
theorem nested [Nonempty I] [Nonempty J] (d : J → I → ℝ) (f : (I → ℝ) → ℝ)
    (hf : Continuous f) :
    ∃ p ∈ solutions d, ∀ q ∈ solutions d, f p.2 ≤ f q.2 := by
  classical
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨w,h⟩ := inner d _ (single_mem_stdSimplex ℝ j)
  obtain ⟨p,hp,e⟩ := (compactSolutions d).exists_isMinOn ⟨_,h⟩
    (hf.comp continuous_snd).continuousOn
  exact ⟨p,hp,fun _ hq => e hq⟩

theorem donorBound (d : J → I → ℝ) (v : J → ℝ) (w : I → ℝ)
    (h : (v,w) ∈ solutions d) (i : I) :
    loss d v w ≤ ∑ j, v j*(d j i)^2 := by
  classical
  have e : loss d v w ≤ loss d v (Pi.single i 1) :=
    Set.mem_iInter₂.mp h.2 _ (single_mem_stdSimplex ℝ i)
  simpa [loss,Pi.single_apply] using e

theorem mixture :
    let d : Unit → Bool → ℝ := fun _ i => if i then 1 else -1
    let w := fun _ : Bool => (1:ℝ)/2
    w ∈ stdSimplex ℝ Bool ∧ loss d (fun _ => 1) w = 0 ∧
      ∀ i, (d () i)^2 = 1 := by
  simp [stdSimplex,loss,Fintype.sum_bool]
  norm_num

end
end TopicsLean.Placebo
