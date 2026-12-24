module
public import TopicsSampling.ListNormal
public import TopicsSampling.GridVariance
public import TopicsSampling.Student
public import TopicsSampling.BenchmarkRisk
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Real TopicsSampling.Ordinal
open scoped Topology
namespace TopicsSampling.ListTest
noncomputable section
variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem items [Fintype I] (A : I → Ω → ℝ)
    (i : ∀ j, MemLp (A j) 2 P) (b : ∀ j, ∀ᵐ w ∂P, A j w = 0 ∨ A j w = 1)
    (ind : Pairwise fun j k => IndepFun (A j) (A k) P) :
    Var[∑ j, A j; P] = ∑ j, (∫ w, A j w ∂P)*(1-∫ w, A j w ∂P) := by
  rw [IndepFun.variance_sum (fun j _ => i j) (fun _ _ _ _ ne => ind ne)]
  exact sum_congr rfl fun j _ => Benchmark.binary (i j) (b j)

def arm [Fintype I] (X : I → Ω → ℝ) (w : Ω) := (∑ j, X j w)/(Fintype.card I:ℝ)

omit [IsProbabilityMeasure P] in
theorem mean [Fintype I] [Nonempty I] (X : I → Ω → ℝ)
    (i : ∀ j, Integrable (X j) P) (μ : ℝ) (h : ∀ j, ∫ w, X j w ∂P = μ) :
    (∫ w, arm X w ∂P) = μ := by
  unfold arm
  rw [integral_div,integral_finsetSum _ (fun j _ => i j)]
  simp [h,mul_div_cancel_left₀ _ (by positivity : (Fintype.card I:ℝ) ≠ 0)]

theorem design {J : Type*} [Fintype I] [Fintype J] (X : I → Ω → ℝ) (Y : J → Ω → ℝ)
    (i : ∀ j, MemLp (X j) 2 P) (k : ∀ j, MemLp (Y j) 2 P)
    (a : Pairwise fun j l => IndepFun (X j) (X l) P)
    (b : Pairwise fun j l => IndepFun (Y j) (Y l) P)
    (c : IndepFun (arm X) (arm Y) P)
    (s v : ℝ) (hx : ∀ j, Var[X j;P] = v+s*(1-s)) (hy : ∀ j, Var[Y j;P] = v) :
    Var[arm X-arm Y;P] = s*(1-s)/Fintype.card I +
      (1/(Fintype.card I:ℝ)+1/(Fintype.card J:ℝ))*v := by
  have r : MemLp (arm X) 2 P := by
    unfold arm
    simp only [div_eq_mul_inv]
    exact (memLp_finsetSum univ (fun j _ => i j)).mul_const _
  have t : MemLp (arm Y) 2 P := by
    unfold arm
    simp only [div_eq_mul_inv]
    exact (memLp_finsetSum univ (fun j _ => k j)).mul_const _
  rw [variance_sub r t,c.covariance_eq_zero r t]
  unfold arm
  rw [Benchmark.integration X i a _ hx,Benchmark.integration Y k b _ hy]
  ring

/-- Pair the independent samples in an arbitrary fixed order. D is
    one experimental count minus its paired control count. -/
theorem rejection {D : ℕ → Ω → ℝ} (i : iIndepFun D P)
    (d : ∀ j, IdentDistrib (D j) (D 0) P P)
    (sq : MemLp (D 0) 2 P) (pos : 0 < Var[D 0;P]) (z : ℝ) :
    Tendsto (fun (n : ℕ) => P.real {w |
      -z < √n * (Ratio.avg D id n w - P[D 0])/√(Var[D 0;P])})
      atTop (𝓝 (Φ z)) := by
  have u := Logit.meanLimit i d measurable_id sq
  have h := Ratio.student u HasLaw.id
    (V:=fun _ _ => Var[D 0;P]) (fun _ => aemeasurable_const)
    (Eventually.of_forall fun _ => tendsto_const_nhds) pos
  let A := fun (n : ℕ) w => √n * (Ratio.avg D id n w - P[D 0])/√(Var[D 0;P])
  have : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have e : normal.map id (frontier (Set.Ioi (-z))) = 0 := by
    rw [Measure.map_id,frontier_Ioi,measure_singleton]
  have l := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto e
  change Tendsto (fun n => P.map (A n) (Set.Ioi (-z))) atTop
    (𝓝 (normal.map id (Set.Ioi (-z)))) at l
  rw [Measure.map_id] at l
  have q : normal.real (Set.Ioi (-z)) = Φ z := by
    simpa [Set.Ioi] using level 0 1 z one_pos
  rw [← q]
  apply ((ENNReal.tendsto_toReal (measure_ne_top normal _)).comp l).congr'
  filter_upwards with n
  change (P.map (A n) (Set.Ioi (-z))).toReal = _
  rw [Measure.map_apply_of_aemeasurable (show AEMeasurable (A n) P from h.forall_aemeasurable n) measurableSet_Ioi]
  rfl

end
end TopicsSampling.ListTest
