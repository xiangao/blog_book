import TopicsLean.Paths

namespace TopicsLean.Paths

/-- Centered recursive SEM in order X,M,Y. Inputs are the six distinct
    entries of the covariance matrix. Positive leading principal minors
    allow the model to reproduce every one with positive variances. -/
theorem saturated (x m y xm xy my : ℝ) (px : 0 < x) (pm : 0 < x*m-xm^2)
    (py : 0 < x*m*y + 2*xm*xy*my - x*my^2 - m*xy^2 - y*xm^2) :
    ∃ a b c u v : ℝ, 0 < u ∧ 0 < v ∧
      xm = c*x ∧ m = c^2*x+u ∧ xy = (a+b*c)*x ∧
      my = c*(a+b*c)*x+b*u ∧ y = (a+b*c)^2*x+b^2*u+v := by
  let d := x*m-xm^2
  let l := x*m*y + 2*xm*xy*my - x*my^2 - m*xy^2 - y*xm^2
  have nz : d ≠ 0 := pm.ne'
  refine ⟨(m*xy-xm*my)/d,(x*my-xm*xy)/d,xm/x,d/x,l/d,
    div_pos pm px,div_pos py pm,?_,?_,?_,?_,?_⟩ <;>
    field_simp [nz] <;> dsimp [d,l] <;> ring

/-- With fixed variances, minimizing the two Gaussian conditional
    quadratic losses separately suffices for joint minimization. -/
theorem recursive {A B : Type*} (L : A → ℝ) (K : B → ℝ)
    (a : A) (b : B) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (∀ x y, L a/s+K b/t ≤ L x/s+K y/t) ↔
    (∀ x, L a ≤ L x) ∧ (∀ y, K b ≤ K y) := by
  constructor
  · intro h
    exact ⟨fun x => (div_le_div_iff_of_pos_right hs).mp (le_of_add_le_add_right (h x b)),
      fun y => (div_le_div_iff_of_pos_right ht).mp (le_of_add_le_add_left (h a y))⟩
  · rintro ⟨p,q⟩ x y
    exact add_le_add (div_le_div_of_nonneg_right (p x) hs.le)
      (div_le_div_of_nonneg_right (q y) ht.le)

/-- The two slope blocks have zero cross covariance in the inverse
    information of the recursive model. Keep the within-Y covariance. -/
theorem uncertainty (a b c va vb vc vab : ℝ) :
    let V := fun x y z : ℝ => x^2*va+y^2*vb+z^2*vc+2*x*y*vab
    (∀ db dc : ℝ, HasDerivAt (fun t => (b+t*db)*(c+t*dc)) (c*db+b*dc) 0) ∧
    V 0 c b = c^2*vb+b^2*vc ∧
    V 1 c b = va + V 0 c b + 2*c*vab ∧
    ∀ da db dc : ℝ, (a+da)+(b+db)*(c+dc) - (a+b*c) =
      da+c*db+b*dc+db*dc := by
  dsimp only
  refine ⟨?_,by ring,by ring,fun _ _ _ => by ring⟩
  intro db dc
  simpa [mul_comm db c] using ((((hasDerivAt_id' (0:ℝ)).mul_const db).const_add b).mul
    (((hasDerivAt_id' (0:ℝ)).mul_const dc).const_add c))

end TopicsLean.Paths
