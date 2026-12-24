module
public import TopicsSampling.FoldLimit
public import TopicsSampling.Student

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TopicsSampling.Fold
noncomputable section

variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

theorem squareSmall (h : TendstoInMeasure P X atTop 0) :
    TendstoInMeasure P (fun n w => X n w ^ 2) atTop 0 := by
  apply tail.mpr
  intro ε he
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (tail.mp h _ (Real.sqrt_pos.mpr he))
  intro w hw
  change ε ≤ |X n w ^ 2| at hw
  rw [abs_of_nonneg (sq_nonneg _)] at hw
  exact Real.sqrt_le_iff.mpr ⟨abs_nonneg _,by simpa using hw⟩

def avg (n : ℕ) (x : ℕ → ℝ) : ℝ := (∑ i ∈ range n, x i)/n

def sqAvg (n : ℕ) (x : ℕ → ℝ) : ℝ := avg n (fun i => x i ^ 2)

def prodAvg (n : ℕ) (x y : ℕ → ℝ) := avg n (fun i => x i * y i)

theorem cauchy (n : ℕ) (x y : ℕ → ℝ) :
    prodAvg n x y ^ 2 ≤ sqAvg n x * sqAvg n y := by
  unfold prodAvg sqAvg avg
  rw [div_pow,div_mul_div_comm,pow_two (n:ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

theorem moments (n : ℕ) (x y : ℕ → ℝ) :
    avg n y = avg n x + avg n (y-x) ∧
    sqAvg n y = sqAvg n x + 2*prodAvg n x (y-x) + sqAvg n (y-x) := by
  unfold sqAvg prodAvg avg
  constructor
  · simp only [Pi.sub_apply,sum_sub_distrib,sub_div]
    ring
  · rw [← mul_div_assoc,← add_div,← add_div,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact congrArg (· / (n:ℝ)) (sum_congr rfl (fun i _ => by simp only [Pi.sub_apply]; ring))

theorem vanish {a b : ℕ → ℝ} (h : ∀ n, a n ^ 2 ≤ b n)
    (t : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have z : Tendsto (fun n => Real.sqrt (b n)) atTop (𝓝 0) := by simpa using t.sqrt
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) z
  simpa only [Function.comp_apply,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (h n)

theorem transport (m : ℕ → ℕ) (x y : ℕ → ℕ → ℝ) (a b : ℝ)
    (h : Tendsto (fun n => avg (m n) (x n)) atTop (𝓝 a))
    (k : Tendsto (fun n => sqAvg (m n) (x n)) atTop (𝓝 b))
    (e : Tendsto (fun n => sqAvg (m n) (y n-x n)) atTop (𝓝 0)) :
    Tendsto (fun n => sqAvg (m n) (y n) - avg (m n) (y n)^2) atTop (𝓝 (b-a^2)) := by
  have d := vanish (fun n => cauchy (m n) (x n) (y n-x n)) (by simpa using k.mul e)
  have u : Tendsto (fun n => avg (m n) (y n-x n)) atTop (𝓝 0) := by
    apply vanish _ e
    intro n
    have s := cauchy (m n) (fun _ => 1) (y n-x n)
    have o : sqAvg (m n) (fun _ => 1) ≤ 1 := by
      by_cases q : m n = 0 <;> simp [sqAvg,avg,q]
    simp only [prodAvg,one_mul] at s
    exact s.trans (mul_le_of_le_one_left (by unfold sqAvg avg; positivity) o)
  simp_rw [fun i => (moments (m i) (x i) (y i)).1,fun i => (moments (m i) (x i) (y i)).2]
  simpa using ((k.add (d.const_mul 2)).add e).sub ((h.add u).pow 2)

variable [Fintype K] {J : K → ℕ → Finset ℕ}
  {D : K → ℕ → ℕ → Ω → ℝ} {B : K → ℕ → Ω → ℝ}

def Error (J : K → ℕ → Finset ℕ) (D : K → ℕ → ℕ → Ω → ℝ)
    (B : K → ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ) (Y : ℕ → ℕ → Ω → ℝ) :=
  ∀ k n, ∀ i ∈ J k n, ∀ w, Y n i w = X i w + D k n i w + B k n w

theorem empirical (v : Split P J D B) (Y : ℕ → ℕ → Ω → ℝ)
    (err : Error J D B X Y) :
    TendstoInMeasure P (fun n w => sqAvg n (fun i => Y n i w - X i w)) atTop 0 := by
  have b (k : K) := squareSmall (v.drift k)
  have t (k : K) := combine (meanSquare (v.valid k)) (b k)
  apply smaller (finite univ _ (fun k => combine (t k) (t k)))
  filter_upwards [eventually_gt_atTop 0] with n hn w
  have hp : (0:ℝ) < n := by positivity
  refine (abs_of_nonneg (by unfold sqAvg avg; positivity)).le.trans (le_trans ?_ (le_abs_self _))
  unfold sqAvg avg
  rw [← v.cover n (fun i => (Y n i w - X i w)^2),Finset.sum_div]
  apply sum_le_sum
  intro k _
  have u : (∑ i ∈ J k n, (Y n i w-X i w)^2) ≤
      ∑ i ∈ J k n, (2*(D k n i w)^2 + 2*(B k n w)^2) := by
    apply sum_le_sum
    intro i hi
    rw [err k n i hi w]
    nlinarith [sq_nonneg (D k n i w - B k n w)]
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at u
  refine (div_le_div_of_nonneg_right u hp.le).trans ?_
  have c : ((J k n).card:ℝ) ≤ n := by exact_mod_cast (v.valid k).size n
  have l : (n:ℝ) ≤ n*(n:ℝ) := le_mul_of_one_le_right hp.le (by exact_mod_cast hn)
  unfold squares
  rw [mul_pow,Real.sq_sqrt hp.le]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (c.trans l) (sq_nonneg (B k n w))]

def varianceEst (Y : ℕ → ℕ → Ω → ℝ) (n : ℕ) (w : Ω) :=
  (sqAvg n (fun i => Y n i w) - avg n (fun i => Y n i w)^2) * ((n:ℝ)/(n-1))

/-- An empirical variance with denominator n-1. The fitted scores need
    not be independent. Only the oracle scores below are iid. -/
theorem consistent (v : Split P J D B) (Y : ℕ → ℕ → Ω → ℝ)
    (err : Error J D B X Y) (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (i : MemLp (X 0) 2 P) (m : ∀ n, AEMeasurable (varianceEst Y n) P) :
    TendstoInMeasure P (varianceEst Y) atTop (fun _ => Var[X 0; P]) := by
  have a := Ratio.average ind idn measurable_id (i.integrable (by norm_num))
  have b := Ratio.average ind idn (show Measurable (fun x : ℝ => x^2) by fun_prop) i.integrable_sq
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (m n).aestronglyMeasurable)).mpr
  intro s hs
  obtain ⟨u,hu,e⟩ := ((empirical v Y err).comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨u,hu,?_⟩
  filter_upwards [a,b,e] with w ha hb he
  have t := (hs.comp hu).tendsto_atTop
  have l := transport (s ∘ u) (fun _ j => X j w) (fun n j => Y (s (u n)) j w)
    (P[X 0]) (∫ w, X 0 w ^ 2 ∂P) (ha.comp t) (hb.comp t) he
  rw [variance_eq_sub i]
  simpa only [varianceEst,Function.comp_apply,Pi.pow_apply,mul_one] using l.mul ((Ratio.adjustment 1).comp t)

theorem standardize {A V : ℕ → Ω → ℝ} {q : ℝ}
    (clt : TendstoInDistribution A atTop id (fun _ => P) (gaussianReal 0 q.toNNReal))
    (meas : ∀ n, AEMeasurable (V n) P)
    (cons : TendstoInMeasure P V atTop (fun _ => q)) (pos : 0 < q) :
    TendstoInDistribution (fun n w => A n w / Real.sqrt (V n w))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  let T := fun n w => (Real.sqrt (V n w))⁻¹
  have mt : ∀ n, AEMeasurable (T n) P := fun n => (meas n).sqrt.inv
  have ct : TendstoInMeasure P T atTop (fun _ => (Real.sqrt q)⁻¹) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mt n).aestronglyMeasurable)).mpr
    intro s hs
    obtain ⟨u,hu,e⟩ := (cons.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨u,hu,?_⟩
    filter_upwards [e] with w hw
    exact hw.sqrt.inv₀ (by positivity)
  have joint := clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop) ct mt
  have law : HasLaw id (gaussianReal 0 q.toNNReal) (gaussianReal 0 q.toNNReal) :=
    ⟨aemeasurable_id,Measure.map_id⟩
  have std := gaussianReal_div_const law (Real.sqrt q)
  have eq : NNReal.mk (Real.sqrt q ^ 2) (sq_nonneg _) = q.toNNReal := by
    ext
    simp [Real.sq_sqrt pos.le, Real.toNNReal_of_nonneg pos.le]
  rw [zero_div,eq,div_self (by positivity : q.toNNReal ≠ 0)] at std
  simp only [div_eq_mul_inv] at std ⊢
  exact Ratio.changeLaw joint std

/-- The usual one-step standard error is the standard deviation of the
    held-out uncentered scores divided by the square root of sample size. -/
theorem student (v : Split P J D B) (Y : ℕ → ℕ → Ω → ℝ) (θ : ℝ)
    (err : Error J D B X Y) (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (i : MemLp (X 0) 2 P) (m : P[X 0] = θ)
    (ma : ∀ n, AEMeasurable (step J D B X n) P)
    (mv : ∀ n, AEMeasurable (varianceEst Y n) P) (pos : 0 < Var[X 0; P]) :
    TendstoInDistribution (fun (n : ℕ) w =>
      Real.sqrt n * (avg n (fun j => Y n j w) - θ) / Real.sqrt (varianceEst Y n w))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have eq (n : ℕ) (w : Ω) : avg n (fun j => Y n j w) = step J D B X n w := by
    unfold avg step
    rw [← v.cover n (fun i => Y n i w)]
    apply congrArg (· / (n:ℝ))
    exact sum_congr rfl (fun k _ => sum_congr rfl (fun j hj => err k n j hj w))
  simp_rw [eq]
  exact standardize (normal v X θ ind idn i m ma) mv (consistent v Y err ind idn i mv) pos

end
end TopicsSampling.Fold
