module
public import TopicsSampling.Ratio
public import Mathlib.Probability.Moments.Covariance

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace TopicsSampling.Bartik
noncomputable section
variable {S Ω T : Type*} [Fintype T] [MeasurableSpace S] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
  (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)

def pooled (X : ℕ → Ω → S) (b y : T → S → ℝ) (n : ℕ) (w : Ω) :=
  ∑ t, (Ratio.avg X (b t*y t) n w - Ratio.avg X (b t) n w * Ratio.avg X (y t) n w)

def population (P : Measure Ω) (X : ℕ → Ω → S) (b y : T → S → ℝ) :=
  ∑ t, cov[b t ∘ X 0,y t ∘ X 0;P]

include ind ident in
theorem pooledLaw (b y : T → S → ℝ)
    (mb : ∀ t, Measurable (b t)) (my : ∀ t, Measurable (y t))
    (ib : ∀ t, MemLp (b t ∘ X 0) 2 P) (iy : ∀ t, MemLp (y t ∘ X 0) 2 P) :
    ∀ᵐ w ∂P, Tendsto (fun n => pooled X b y n w) atTop (𝓝 (population P X b y)) := by
  have one : ∀ᵐ w ∂P, ∀ t, Tendsto (fun n =>
      Ratio.avg X (b t*y t) n w - Ratio.avg X (b t) n w * Ratio.avg X (y t) n w)
        atTop (𝓝 cov[b t ∘ X 0,y t ∘ X 0;P]) := by
    rw [ae_all_iff]
    intro t
    have i : Integrable ((b t*y t) ∘ X 0) P := (ib t).integrable_mul (iy t)
    rw [covariance_eq_sub (ib t) (iy t)]
    filter_upwards [Ratio.average ind ident ((mb t).mul (my t)) i,
      Ratio.average ind ident (mb t) ((ib t).integrable (by norm_num)),
      Ratio.average ind ident (my t) ((iy t).integrable (by norm_num))] with w h a c
    exact h.sub (a.mul c)
  filter_upwards [one] with w h
  exact tendsto_finsetSum _ fun t _ => h t

omit [MeasurableSpace S] in
theorem structural (b x y e : T → S → ℝ) (a : T → ℝ) (β : ℝ)
    (model : ∀ t s, y t s = β*x t s + e t s + a t)
    (ib : ∀ t, MemLp (b t ∘ X 0) 2 P) (ix : ∀ t, MemLp (x t ∘ X 0) 2 P)
    (ie : ∀ t, MemLp (e t ∘ X 0) 2 P) :
    population P X b y = β * population P X b x + population P X b e := by
  unfold population
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have l := (ix t).const_mul β
  have eq : y t ∘ X 0 = fun w => ((fun u => β * (x t ∘ X 0) u) + e t ∘ X 0) w + a t :=
    funext fun w => model _ _
  rw [eq,covariance_add_const_right ((l.add (ie t)).integrable (by norm_num)),
    covariance_add_right (ib t) l (ie t),covariance_const_mul_right]

include ind ident in
/-- Conditional on national shocks, sample independent locations. Allow
    dependence across dates within a location. For OLS put b = x and
    retain the omitted structural moment. For valid IV it vanishes. -/
theorem panelLimit (b x y e : T → S → ℝ) (a : T → ℝ) (β : ℝ)
    (model : ∀ t s, y t s = β*x t s + e t s + a t)
    (mb : ∀ t, Measurable (b t)) (mx : ∀ t, Measurable (x t))
    (my : ∀ t, Measurable (y t)) (ib : ∀ t, MemLp (b t ∘ X 0) 2 P)
    (ix : ∀ t, MemLp (x t ∘ X 0) 2 P) (iy : ∀ t, MemLp (y t ∘ X 0) 2 P)
    (ie : ∀ t, MemLp (e t ∘ X 0) 2 P) (rank : population P X b x ≠ 0) :
    ∀ᵐ w ∂P, (∀ᶠ n in atTop, pooled X b x n w ≠ 0) ∧
      Tendsto (fun n => pooled X b y n w / pooled X b x n w) atTop
        (𝓝 (β + population P X b e / population P X b x)) := by
  filter_upwards [pooledLaw ind ident b y mb my ib iy,pooledLaw ind ident b x mb mx ib ix]
    with w r f
  have h := r.div f rank
  rw [structural b x y e a β model ib ix ie,add_div,mul_div_cancel_right₀ _ rank] at h
  exact ⟨f.eventually_ne rank,h⟩

/-- Independent centered shocks conditional on fixed exposures and
    structural errors. The event excludes weak first stages. -/
theorem shockBound {K : Type*} [Fintype K] (r : K → ℝ) (G : K → Ω → ℝ)
    (indep : iIndepFun G P) (m : ∀ k, ∫ w, G k w ∂P = 0)
    (h : ∀ k, MemLp (G k) 2 P) (D : Ω → ℝ) {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) :
    P {w | δ ≤ |D w| ∧ c ≤ |(∑ k, r k * G k w) / D w|} ≤
      ENNReal.ofReal ((∑ k, r k ^ 2 * Var[G k;P]) / (c * δ)^2) := by
  let Z := fun k w => r k * G k w
  have z (k) : MemLp (Z k) 2 P := (h k).const_mul _
  have M : MemLp (∑ k, Z k) 2 P := memLp_finsetSum' _ fun k _ => z k
  have v : Var[∑ k, Z k;P] = ∑ k, r k ^ 2 * Var[G k;P] := by
    rw [IndepFun.variance_sum (fun k _ => z k)]
    · simp only [Z,variance_const_mul]
    · exact fun i _ j _ ne => (indep.indepFun ne).comp
        (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have e : ∫ w, (∑ k, Z k) w ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => (z k).integrable (by norm_num)]
    simp [Z,integral_const_mul,m]
  have b := meas_ge_le_variance_div_sq M (mul_pos hc hd)
  rw [v,e] at b
  refine le_trans (measure_mono ?_) b
  rintro w ⟨dw,hw⟩
  rw [abs_div,le_div_iff₀ (hd.trans_le dw)] at hw
  simp only [Set.mem_ofPred_eq,sub_zero,Finset.sum_apply,Z]
  exact (mul_le_mul_of_nonneg_left dw hc.le).trans hw

end
end TopicsSampling.Bartik
