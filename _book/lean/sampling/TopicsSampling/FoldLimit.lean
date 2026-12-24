module
public import TopicsSampling.FoldRisk

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TopicsSampling.Fold
noncomputable section

variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : ℕ → Ω → ℝ}

theorem smaller (hx : TendstoInMeasure P X atTop 0)
    (bound : ∀ᶠ n in atTop, ∀ w, |Y n w| ≤ |X n w|) :
    TendstoInMeasure P Y atTop 0 := by
  apply tail.mpr
  intro ε he
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (tail.mp hx ε he)
  filter_upwards [bound] with n hn
  exact measureReal_mono (fun w hw => le_trans hw (hn w))

theorem combine (hx : TendstoInMeasure P X atTop 0) (hy : TendstoInMeasure P Y atTop 0) :
    TendstoInMeasure P (fun n w => X n w + Y n w) atTop 0 := by
  apply tail.mpr
  intro ε he
  have v := (tail.mp hx _ (half_pos he)).add (tail.mp hy _ (half_pos he))
  rw [zero_add] at v
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) v
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro w hw
  by_cases a : ε/2 ≤ |X n w|
  · exact Or.inl a
  · right
    change ε ≤ |X n w + Y n w| at hw
    change ε/2 ≤ |Y n w|
    linarith [abs_add_le (X n w) (Y n w)]

theorem finite (J : Finset K) (A : K → ℕ → Ω → ℝ)
    (h : ∀ k, TendstoInMeasure P (A k) atTop 0) :
    TendstoInMeasure P (fun n w => ∑ k ∈ J, A k n w) atTop 0 := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact tail.mpr (fun ε hε => by simp [not_le.mpr hε])
  | @insert k s hk ih =>
    simp only [sum_insert hk]
    exact combine (h k) ih

variable [Fintype K] {J : K → ℕ → Finset ℕ}
  {D : K → ℕ → ℕ → Ω → ℝ} {B : K → ℕ → Ω → ℝ}

/-- Within each fold the fitted and oracle scores differ by D plus B.
    B is the conditional drift, common to held-out rows of that fold.
    The partition condition counts every row exactly once. -/
structure Split (P : Measure Ω) (J : K → ℕ → Finset ℕ)
    (D : K → ℕ → ℕ → Ω → ℝ) (B : K → ℕ → Ω → ℝ) where
  cover : ∀ n (f : ℕ → ℝ), (∑ k, ∑ i ∈ J k n, f i) = ∑ i ∈ range n, f i
  valid : ∀ k, Valid P (J k) (D k)
  drift : ∀ k, TendstoInMeasure P (fun (n : ℕ) w => Real.sqrt n * B k n w) atTop 0

def step (J : K → ℕ → Finset ℕ) (D : K → ℕ → ℕ → Ω → ℝ)
    (B : K → ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) :=
  (∑ k, ∑ i ∈ J k n, (X i w + D k n i w + B k n w)) / n

def weight (J : ℕ → Finset ℕ) (B : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) :=
  (Real.sqrt n)⁻¹ * ((J n).card * B n w)

theorem weighted (v : Split P J D B) (k : K) :
    TendstoInMeasure P (weight (J k) (B k)) atTop 0 := by
  apply smaller (v.drift k)
  filter_upwards [eventually_gt_atTop 0] with n hn w
  have hp : 0 < Real.sqrt n := by positivity
  simp only [weight,abs_mul,abs_inv,abs_of_pos hp,Nat.abs_cast]
  rw [inv_mul_le_iff₀ hp,← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (v.valid k).size n) (abs_nonneg _)

omit [IsProbabilityMeasure P] in
theorem expansion (v : Split P J D B) (X : ℕ → Ω → ℝ) (θ : ℝ)
    (n : ℕ) (w : Ω) (hn : 0 < n) :
    Real.sqrt n * (step J D B X n w - θ) -
    (Real.sqrt n)⁻¹ * ((∑ i ∈ range n, X i w) - n*θ) =
      ∑ k, (noise (J k) (D k) n w + weight (J k) (B k) n w) := by
  have hp : 0 < Real.sqrt n := by positivity
  have u : (Real.sqrt n)⁻¹ * n = Real.sqrt n := by
    apply mul_left_cancel₀ hp.ne'
    rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have e : Real.sqrt n / n = (Real.sqrt n)⁻¹ :=
    (div_eq_iff (by positivity : (n:ℝ) ≠ 0)).mpr u.symm
  simp only [step,noise,weight,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    v.cover n (fun i => X i w)]
  rw [mul_sub,← mul_div_assoc, mul_div_right_comm,e,mul_sub,← mul_assoc _ (n:ℝ) θ,u]
  ring

theorem linear (v : Split P J D B) (X : ℕ → Ω → ℝ) (θ : ℝ) :
    TendstoInMeasure P (fun (n : ℕ) w =>
      Real.sqrt n * (step J D B X n w - θ) -
      (Real.sqrt n)⁻¹ * ((∑ i ∈ range n, X i w) - n*θ)) atTop 0 := by
  apply smaller (finite univ _ (fun k => combine (centeredSum (v.valid k)) (weighted v k)))
  filter_upwards [eventually_gt_atTop 0] with n hn w
  rw [expansion v X θ n w hn]

theorem normal (v : Split P J D B) (X : ℕ → Ω → ℝ) (θ : ℝ)
    (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (i : MemLp (X 0) 2 P) (m : P[X 0] = θ)
    (meas : ∀ n, AEMeasurable (step J D B X n) P) :
    TendstoInDistribution (fun (n : ℕ) w => Real.sqrt n * (step J D B X n w - θ))
      atTop id (fun _ => P) (gaussianReal 0 Var[X 0; P].toNNReal) := by
  have law : HasLaw id (gaussianReal 0 Var[X 0; P].toNNReal)
      (gaussianReal 0 Var[X 0; P].toNNReal) := ⟨aemeasurable_id,Measure.map_id⟩
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub law i ind idn
  rw [m] at h
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ h (linear v X θ)
    (fun n => aemeasurable_const.mul ((meas n).sub aemeasurable_const))

end
end TopicsSampling.Fold
