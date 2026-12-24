module
public import TopicsSampling.LogitWald
public import TopicsSampling.MovingGrid

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset RealInnerProductSpace
open scoped Topology

namespace TopicsSampling.Logit
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E × ℝ} {b : E} {J : (E →L[ℝ] E)ˣ}

noncomputable def influenceMap (J : (E →L[ℝ] E)ˣ) (D : E →L[ℝ] ℝ) :=
  D.comp (-J.inv)

noncomputable def combined (J : (E →L[ℝ] E)ˣ) (D : E →L[ℝ] ℝ) (b : E)
    (r : E → ℝ) (d : ℝ) (z : E × ℝ) :=
  influenceMap J D (grad z b) + d * r z.1

theorem linearVariance (reg : Regular P X b J) (model : Binary P (X 0) b)
    (D : E →L[ℝ] ℝ) :
    Var[fun ω => influenceMap J D (grad (X 0 ω) b); P] = quad J.inv D := by
  let t := (InnerProductSpace.toDual ℝ E).symm (influenceMap J D)
  let v := (InnerProductSpace.toDual ℝ E).symm D
  have tv (w : E) : ⟪t,w⟫ = D (-(J.inv w)) := InnerProductSpace.toDual_symm_apply
  have eq (w : E) : influenceMap J D w = ⟪w,t⟫ :=
    (tv w).symm.trans (real_inner_comm w t)
  simp_rw [eq]
  rw [information reg model t,tv,← mul_apply_eq_comp,J.inv_val,one_apply_eq_self,map_neg]
  have dv : ⟪v,t⟫ = D t := InnerProductSpace.toDual_symm_apply
  rw [← dv,real_inner_comm t v,tv,map_neg,neg_neg]
  rfl

theorem noCrossTerm (reg : Regular P X b J) (model : Binary P (X 0) b)
    (L : E →L[ℝ] ℝ) {f : E → ℝ} (mf : Measurable f)
    (mom : MemLp (fun ω => f (X 0 ω).1) 2 P) :
    cov[fun ω => L (grad (X 0 ω) b), fun ω => f (X 0 ω).1; P] = 0 := by
  have h := reg.moment.continuousLinearMap_comp L
  rw [covariance_eq_sub h mom,L.integral_comp_comm (reg.moment.integrable (by norm_num)),
    reg.center,map_zero,zero_mul,sub_zero]
  have m : Integrable (fun ω => L (grad (X 0 ω) b) * f (X 0 ω).1) P :=
    h.integrable_mul mom
  simp only [Pi.mul_apply,grad,map_smul,smul_eq_mul,mul_assoc] at m ⊢
  exact model.mean (fun x => L x * f x) (L.continuous.measurable.mul mf) m

/-- Influence calculation for evaluating at the population mean. -/
theorem combinedLaw (reg : Regular P X b J) (model : Binary P (X 0) b)
    (D : E →L[ℝ] ℝ) {r : E → ℝ} (mr : Measurable r)
    (mom : MemLp (fun ω => r (X 0 ω).1) 2 P) (d : ℝ) :
    MemLp (fun ω => combined J D b r d (X 0 ω)) 2 P ∧
    (∫ ω, combined J D b r d (X 0 ω) ∂P) = d * ∫ ω, r (X 0 ω).1 ∂P ∧
    Var[fun ω => combined J D b r d (X 0 ω); P] =
      quad J.inv D + d^2 * Var[fun ω => r (X 0 ω).1; P] := by
  have u := reg.moment.continuousLinearMap_comp (influenceMap J D)
  have v := mom.const_mul d
  refine ⟨u.add v,?_,?_⟩
  · unfold combined
    rw [integral_add (u.integrable (by norm_num)) (v.integrable (by norm_num)),
      (influenceMap J D).integral_comp_comm (reg.moment.integrable (by norm_num)),
      reg.center,map_zero,zero_add,integral_const_mul]
  · refine (variance_add u v).trans ?_
    rw [linearVariance reg model D, noCrossTerm reg model _ (f := fun x => d * r x)
      (measurable_const.mul mr) v,variance_const_mul, mul_zero,add_zero]

/-- Scalar CLT expressed in terms of the sample mean. -/
theorem meanLimit {S : Type*} [MeasurableSpace S] {Y : ℕ → Ω → S}
    (ind : iIndepFun Y P) (idn : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {r : S → ℝ} (mr : Measurable r) (mom : MemLp (fun ω => r (Y 0 ω)) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (Ratio.avg Y r n ω - ∫ ω, r (Y 0 ω) ∂P)) atTop id (fun _ => P)
      (gaussianReal 0 (Var[fun ω => r (Y 0 ω); P]).toNNReal) := by
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ω => r (Y i ω))
    HasLaw.id mom (ind.comp _ (fun _ => mr)) (fun i => (idn i).comp mr)
  refine clt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
  unfold Ratio.avg
  by_cases hn : n = 0
  · simp [hn]
  have eq : (Real.sqrt n)⁻¹ * (n:ℝ) = Real.sqrt n := by
    nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    field_simp
  dsimp only
  rw [mul_sub,← mul_assoc,eq,mul_sub]
  congr 1
  conv_rhs => lhs; rw [← eq]
  field_simp

end TopicsSampling.Logit
