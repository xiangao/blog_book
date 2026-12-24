import TopicsLean.Interactions

namespace TopicsLean.Logit
open TopicsLean.Interactions

noncomputable def prob (z : ℝ) := (1 + Real.exp (-z))⁻¹
noncomputable def density (z : ℝ) := prob z * (1 - prob z)
noncomputable def curve (z : ℝ) := density z * (1 - 2 * prob z)

theorem probabilityDerivative (z : ℝ) : HasDerivAt prob (density z) z := by
  have ne : 1 + Real.exp (-z) ≠ 0 := by positivity
  have h := ((((hasDerivAt_id' z).neg).exp).const_add 1).inv ne
  unfold prob density
  unfold prob
  convert h using 1
  field_simp
  ring

theorem densityDerivative (z : ℝ) : HasDerivAt density (curve z) z := by
  have dh := probabilityDerivative z
  unfold density curve
  convert dh.mul (dh.const_sub 1) using 1
  ring

theorem curveDerivative (z : ℝ) :
    HasDerivAt curve (curve z * (1 - 2 * prob z) - 2 * density z ^ 2) z := by
  unfold curve
  convert (densityDerivative z).mul (((probabilityDerivative z).const_mul 2).const_sub 1) using 1
  unfold curve
  ring

/-- Chapter 2. The fitted slope as a function of the second covariate. -/
theorem logitSlope (a b c d x y : ℝ) :
    deriv (fun t => prob (index a b c d t y)) x =
      density (index a b c d x y) * (b + d*y) :=
  ((probabilityDerivative _).comp x (slope a b c d x y)).deriv

theorem logitMixed (a b c d x y : ℝ) :
    HasDerivAt (fun s => deriv (fun t => prob (index a b c d t s)) x)
      (d * density (index a b c d x y) + (b+d*y)*(c+d*x)*curve (index a b c d x y)) y :=
  mixedPartial prob density a b c d x y _ probabilityDerivative (densityDerivative _)

/-- For a=b=0 and c=d=1, the difference across the two endpoints
    and the local derivative have the following distinct formulas. -/
theorem endpointExample :
    let s := fun y => deriv (fun t => prob (index 0 0 1 1 t y)) 0
    deriv s 0 = 1/4 ∧ s 1 - s (-1) = 2 * density 1 := by
  intro s
  constructor
  · have h := (logitMixed 0 0 1 1 0 0).deriv
    change deriv s 0 = _ at h
    rw [h]
    norm_num [density, prob, index]
  · unfold s
    rw [logitSlope, logitSlope]
    simp only [index, density, prob]
    norm_num [Real.exp_neg]
    have h := Real.exp_pos 1
    field_simp
    ring

/-- Directional derivatives for delta-method inference. At a fixed
    (x,y), z is the index, u and v its slopes, and d its product
    coefficient. All four quantities change under perturbation. -/
theorem slopeDirection (z u dz du : ℝ) :
    HasDerivAt (fun t => density (z+t*dz)*(u+t*du))
      (curve z*dz*u + density z*du) 0 := by
  have h := (densityDerivative (z+0*dz)).comp 0
    (((hasDerivAt_id' (0:ℝ)).mul_const dz).const_add z)
  simpa [Function.comp_def] using h.mul (((hasDerivAt_id' (0:ℝ)).mul_const du).const_add u)

theorem mixedDirection (z u v d dz du dv dd : ℝ) :
    HasDerivAt (fun t => density (z+t*dz)*(d+t*dd) +
      curve (z+t*dz)*(u+t*du)*(v+t*dv))
      (curve z*dz*d + density z*dd +
        ((curve z * (1 - 2 * prob z) - 2 * density z ^ 2)*dz*u + curve z*du)*v +
        curve z*u*dv) 0 := by
  have h := (curveDerivative (z+0*dz)).comp 0
    (((hasDerivAt_id' (0:ℝ)).mul_const dz).const_add z)
  have hu := ((hasDerivAt_id' (0:ℝ)).mul_const du).const_add u
  have hv := ((hasDerivAt_id' (0:ℝ)).mul_const dv).const_add v
  simpa [Function.comp_def, add_assoc] using
    (slopeDirection z d dz dd).add ((h.mul hu).mul hv)

/-- A finite contrast of slopes can exceed the derivative at the
    midpoint even though the contrast per unit is below it. -/
theorem endpointInequalities :
    let s := fun y => deriv (fun t => prob (index 0 0 1 1 t y)) 0
    (s 1 - s (-1))/2 < deriv s 0 ∧ deriv s 0 < s 1 - s (-1) := by
  intro s
  have h : deriv s 0 = 1/4 ∧ s 1 - s (-1) = 2 * density 1 := endpointExample
  rw [h.1,h.2]
  have hp : density 1 = Real.exp 1/(1+Real.exp 1)^2 := by
    unfold density prob
    rw [Real.exp_neg]
    have h0 := Real.exp_pos 1
    field_simp
    ring
  rw [hp, ← mul_div_assoc]
  have hlo : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hhi : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he : 0 < 1 + Real.exp 1 := by linarith
  have hpos := pow_pos he 2
  constructor
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2), div_lt_iff₀ hpos]
    nlinarith
  · rw [lt_div_iff₀ hpos]
    nlinarith

end TopicsLean.Logit
