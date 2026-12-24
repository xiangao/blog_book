module
public import TopicsSampling.CountRoot
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace TopicsSampling.Count
noncomputable section

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → S} {x y : S → ℝ}

def rows (X : ℕ → Ω → S) (f : S → ℝ) (w : Ω) (i : ℕ) := f (X i w)

theorem moments {Z : Ω → ℝ} (law : HasLaw Z (gaussianReal 0 1) P) (b : ℝ) :
    Integrable (fun w => exp (b*Z w)) P ∧ Integrable (fun w => Z w*exp (b*Z w)) P ∧
    (∫ w, exp (b*Z w) ∂P) = exp (b^2/2) ∧
    (∫ w, Z w*exp (b*Z w) ∂P) = b*exp (b^2/2) := by
  have val (t : ℝ) : mgf Z P t = exp (t^2/2) := by simpa using mgf_gaussianReal law t
  have good (t : ℝ) : Integrable (fun w => exp (t*Z w)) P := by
    rw [← mgf_pos_iff, val]
    exact exp_pos _
  have all : integrableExpSet Z P = Set.univ := Set.eq_univ_of_forall good
  have h : b ∈ interior (integrableExpSet Z P) := by simp [all]
  refine ⟨good b,?_,val b,?_⟩
  · simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 1
  have d : HasDerivAt (mgf Z P) (b*exp (b^2/2)) b := by
    rw [funext val]
    convert! (((hasDerivAt_id' b).pow 2).div_const 2).exp using 1
    simp only [Pi.pow_apply]
    ring
  exact (hasDerivAt_mgf h).unique d

variable (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
  (mx : Measurable x) (my : Measurable y) (law : HasLaw (x ∘ X 0) (gaussianReal 0 1) P)
  (iy : Integrable (y ∘ X 0) P) (iz : Integrable ((x*y) ∘ X 0) P)
  {m b : ℝ} (pos : 0 < m) (mean : ∫ w, y (X 0 w) ∂P = m)
  (cross : ∫ w, x (X 0 w)*y (X 0 w) ∂P = m*b)

include ind idn mx law in
theorem design (t : ℝ) : ∀ᵐ w ∂P,
    Tendsto (fun n => mass (rows X x w) n t) atTop (𝓝 (exp (t^2/2))) ∧
    Tendsto (fun n => first (rows X x w) n t) atTop (𝓝 (t*exp (t^2/2))) := by
  obtain ⟨i,j,e,f⟩ := moments law t
  rw [← f,← e]
  exact (Ratio.average ind idn (f:=fun r => exp (t*x r)) (by fun_prop) i).and
    (Ratio.average ind idn (f:=fun r => x r*exp (t*x r)) (by fun_prop) j)

include ind idn mx my law iy iz pos mean cross in
theorem enclose {l u : ℝ} (h : l < b) (k : b < u) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop,
      (∃! t, ∃ a, fit (rows X x w) (rows X y w) n a t) ∧
      ∀ a t, fit (rows X x w) (rows X y w) n a t → l < t ∧ t < u := by
  filter_upwards [design ind idn mx law l,design ind idn mx law u,
    Ratio.consistent ind idn (mx.mul my) my iz iy pos mean cross] with w low high mid
  let s := rows X x w
  let z := rows X y w
  have c : Tendsto (fun n => center s z n) atTop (𝓝 b) := mid.2
  have left := low.2.sub (c.mul low.1)
  have right := high.2.sub (c.mul high.1)
  have a := left.eventually_lt_const (sub_neg.mpr (mul_lt_mul_of_pos_right h (exp_pos _)))
  have d := right.eventually_const_lt (sub_pos.mpr (mul_lt_mul_of_pos_right k (exp_pos _)))
  filter_upwards [mid.1,a,d,eventually_gt_atTop (0:ℕ)] with n hy hl hu hn
  obtain ⟨⟨t,ht,uniq⟩,inside⟩ := bracket (x:=s) (r:=center s z n) hn (h.trans k) hl hu
  have eq := profile (x:=s) (y:=z) hn hy
  refine ⟨⟨t,⟨_,(eq _ t).mpr ⟨rfl,ht⟩⟩,?_⟩,fun p q hq => inside q ((eq p q).mp hq).2⟩
  rintro q ⟨p,hq⟩
  exact uniq q ((eq p q).mp hq).2

theorem tangent (s : ℕ → ℝ) (n : ℕ) (a d : ℝ) :
    mass s n a + (d-a)*first s n a ≤ mass s n d := by
  unfold mass first
  rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (d*s i-a*s i)) (exp_pos (a*s i)).le
  rw [← exp_add,sub_add_cancel] at h
  linarith

include ind idn mx my law iy iz pos mean cross in
/-- Chapter 23. On a single probability-one set, the profiled root
    exists and is unique eventually. Every exact score selector converges.
    No Poisson distribution or conditional variance restriction is used. -/
theorem consistent : ∀ᵐ w ∂P,
    (∀ᶠ n in atTop, ∃! t, ∃ a, fit (rows X x w) (rows X y w) n a t) ∧
    ∀ a t : ℕ → ℝ, (∀ᶠ n in atTop, fit (rows X x w) (rows X y w) n (a n) (t n)) →
      Tendsto t atTop (𝓝 b) ∧ Tendsto a atTop (𝓝 (log m - b^2/2)) := by
  let e (k : ℕ) := (1:ℝ)/(k+1:ℝ)
  have he (k) : 0 < e k := by unfold e; positivity
  have all := ae_all_iff.mpr fun k => enclose ind idn mx my law iy iz pos mean cross
    (sub_lt_self _ (he k)) (lt_add_of_pos_right _ (he k))
  have ylaw := Ratio.average ind idn my iy
  rw [mean] at ylaw
  filter_upwards [all,design ind idn mx law b,ylaw,
    Ratio.consistent ind idn (mx.mul my) my iz iy pos mean cross] with w h hd hy hr
  refine ⟨(h 0).mono fun _ j => j.1,?_⟩
  intro a t ok
  have ht : Tendsto t atTop (𝓝 b) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [h k,ok] with n hn hl
    obtain ⟨l,u⟩ := hn.2 _ _ hl
    change e k < ε at hk
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  refine ⟨ht,?_⟩
  let s := rows X x w
  let z := rows X y w
  have r : Tendsto (center s z) atTop (𝓝 b) := hr.2
  have denom : Tendsto (fun n => 1-(t n-b)*center s z n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((ht.sub (tendsto_const_nhds (x:=b))).mul r)
  have pr : ∀ᶠ n in atTop,
      a n = log (ybar z n/mass s n (t n)) ∧ gap s n (center s z n) (t n) = 0 := by
    filter_upwards [ok,hr.1,eventually_gt_atTop (0:ℕ)] with n hn hz hp
    exact (profile hp hz _ _).mp hn
  have tilt : Tendsto (fun n => mass s n (t n)) atTop (𝓝 (exp (b^2/2))) := by
    have lo := hd.1.add ((ht.sub (tendsto_const_nhds (x:=b))).mul hd.2)
    have up := hd.1.div denom one_ne_zero
    rw [sub_self,zero_mul,add_zero] at lo
    rw [div_one] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
      (.of_forall fun n => tangent s n b (t n)) ?_
    filter_upwards [pr,denom.eventually_const_lt zero_lt_one] with n hn hp
    apply (le_div_iff₀ hp).mpr
    have q := tangent s n (t n) b
    rw [sub_eq_zero.mp hn.2] at q
    linarith
  have l := (hy.div tilt (exp_pos _).ne').log (div_pos pos (exp_pos _)).ne'
  rw [log_div pos.ne' (exp_pos _).ne',log_exp] at l
  exact l.congr' (pr.mono fun n h => h.1.symm)

omit [MeasurableSpace S] in
/-- Apply the two conditional-mean restrictions, tested against one
    and X. This supplies the moments and the intercept in consistent. -/
theorem exponential (hv : HasLaw (x ∘ X 0) (gaussianReal 0 1) P) (a t : ℝ)
    (e : (∫ w, y (X 0 w) ∂P) = ∫ w, exp (a+t*x (X 0 w)) ∂P)
    (f : (∫ w, x (X 0 w)*y (X 0 w) ∂P) = ∫ w, x (X 0 w)*exp (a+t*x (X 0 w)) ∂P) :
    let M := ∫ w, y (X 0 w) ∂P
    0 < M ∧ (∫ w, x (X 0 w)*y (X 0 w) ∂P) = M*t ∧ log M-t^2/2 = a := by
  intro M
  obtain ⟨_,_,h,k⟩ := moments hv t
  simp only [Function.comp_apply] at h k
  simp_rw [exp_add,integral_const_mul,h,← exp_add] at e
  simp_rw [exp_add,mul_left_comm (x _) (exp a),integral_const_mul,k] at f
  unfold M
  rw [e,f,log_exp,exp_add]
  exact ⟨by positivity,by ring,by ring⟩

end
end TopicsSampling.Count
