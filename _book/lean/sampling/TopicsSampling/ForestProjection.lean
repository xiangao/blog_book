module
public import TopicsSampling.ForestMoment

@[expose] public section
open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Real Topology
namespace TopicsSampling.Forest
noncomputable section

theorem second : (∫ x, x^2 ∂N) = (1:ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [N] using h

theorem xMoment : MemLp (fun x : ℝ => x) 2 N :=
  memLp_id_gaussianReal' 2 (by norm_num)

theorem hingeMoment : MemLp (fun x : ℝ => max x 0) 2 N := by
  refine xMoment.mono (by fun_prop) (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs]
  rcases le_total x 0 with h|h
  · simp [max_eq_right h]
  · simp [max_eq_left h]

theorem residualOdd (f : ℝ → ℝ) (m k : ℝ) (h : ∀ x, f x - f (-x) = 2*k*x) :
    (∫ x, x*(f x-m-k*x) ∂N) = 0 := by
  let g := fun x => x*(f x-m-k*x)
  have s : MeasurePreserving (fun x : ℝ => -x) N N :=
    ⟨by fun_prop, by simp [N,gaussianReal_map_neg]⟩
  have a := s.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding g
  have odd (x : ℝ) : g (-x) = -g x := by
    dsimp [g]
    rw [show f (-x) = f x - 2*k*x by linarith [h x]]
    ring
  simp only [odd,integral_neg] at a
  change (∫ x, g x ∂N) = 0
  linarith


theorem nullOrigin : N {0} = 0 :=
  gaussianReal_absolutelyContinuous 0 (by norm_num : (1:NNReal) ≠ 0) (by simp)

noncomputable def risk (f : ℝ → ℝ) (a b : ℝ) :=
  ∫ x, (f x-a-b*x)^2 ∂N

theorem affineLoss (a b : ℝ) :
    (∫ x, (a+b*x)^2 ∂N) = a^2+b^2 := by
  have i := xMoment.integrable (by norm_num)
  have e (x : ℝ) : (a+b*x)^2 = a^2 + (2*a*b)*x + b^2*x^2 := by ring
  simp_rw [e]
  rw [integral_add (f := fun x => a^2+2*a*b*x) ((integrable_const (a^2)).add (i.const_mul (2*a*b)) : Integrable (fun x => a^2+2*a*b*x) N) (xMoment.integrable_sq.const_mul _),
    integral_add (integrable_const _) (i.const_mul _), integral_const_mul,integral_const_mul,second]
  simp [N]

theorem projection (f : ℝ → ℝ) (m k : ℝ) (hf : MemLp f 2 N)
    (hm : (∫ x, f x ∂N) = m) (h : ∀ x, f x - f (-x) = 2*k*x) (a b : ℝ) :
    risk f a b = risk f m k + ((m-a)^2 + (k-b)^2) := by
  let r := fun x => f x-m-k*x
  let g := fun x : ℝ => m-a+(k-b)*x
  have i : MemLp r 2 N := (hf.sub (memLp_const _)).sub (xMoment.const_mul _)
  have j : MemLp g 2 N := (memLp_const _).add (xMoment.const_mul _)
  have z : (∫ x, r x ∂N) = 0 := by
    have u := hf.integrable (by norm_num)
    simp only [r]
    rw [integral_sub (f := fun x => f x - m) (u.sub (integrable_const m) : Integrable (fun x => f x - m) N) ((xMoment.integrable (by norm_num)).const_mul _),
      integral_sub u (integrable_const _),hm,integral_const_mul]
    simp [N]
  have v : (∫ x, x*r x ∂N) = 0 := residualOdd f m k h
  have xr : Integrable (fun x => x*r x) N := xMoment.integrable_mul i
  have rw0 := (i.integrable (by norm_num)).const_mul (2*(m-a))
  have e (x : ℝ) : (f x-a-b*x)^2 = r x^2 + g x^2 +
      (2*(m-a)*r x + 2*(k-b)*(x*r x)) := by dsimp [r,g];ring
  unfold risk
  simp_rw [e]
  rw [integral_add (f := fun x => r x^2+g x^2) (g := fun x => 2*(m-a)*r x + 2*(k-b)*(x*r x)) (i.integrable_sq.add j.integrable_sq : Integrable (fun x => r x^2+g x^2) N)
      (rw0.add (xr.const_mul _) : Integrable (fun x => 2*(m-a)*r x + 2*(k-b)*(x*r x)) N),
    integral_add i.integrable_sq j.integrable_sq,integral_add rw0 (xr.const_mul _),
    integral_const_mul,integral_const_mul,z,v,← affineLoss (m-a) (k-b)]
  simp [r,g]

def Best (f : ℝ → ℝ) (m k : ℝ) :=
  ∀ a b, risk f a b ≤ risk f m k ↔ a = m ∧ b = k

theorem bestOfShape (f : ℝ → ℝ) (m k : ℝ) (hf : MemLp f 2 N)
    (hm : (∫ x, f x ∂N) = m) (h : ∀ x, f x - f (-x) = 2*k*x) : Best f m k := by
  intro a b
  rw [projection f m k hf hm h a b]
  constructor
  · intro e
    have g : (m-a)^2 = 0 := by nlinarith [sq_nonneg (k-b)]
    have l : (k-b)^2 = 0 := by nlinarith
    exact ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp g)).symm,(sub_eq_zero.mp (sq_eq_zero_iff.mp l)).symm⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem threeFits :
    Best (fun x => 1+x) 1 1 ∧ Best (fun x => max x 0) (1/√(2*π)) (1/2) ∧
    Best (fun x => log (x^2)) (-eulerMascheroniConstant-log 2) 0 := by
  refine ⟨bestOfShape _ _ _ ((memLp_const _).add xMoment) ?_ (by intro x;ring),
    bestOfShape _ _ _ hingeMoment hingeMean ?_,
    bestOfShape _ _ _ logMoment logMean (by intro x;simp)⟩
  · rw [integral_add (integrable_const _) (xMoment.integrable (by norm_num))]
    simp [N]
  · intro x
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      ring

end
end TopicsSampling.Forest
