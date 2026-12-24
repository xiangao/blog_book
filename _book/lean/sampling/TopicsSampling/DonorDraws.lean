module
public import TopicsSampling.BartikLimit

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace TopicsSampling.Donor
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

def spread (X : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) :=
  (∑ j ∈ range n, X j w ^ 2)/n - ((∑ j ∈ range n, X j w)/n)^2

theorem populationDivisor (x : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    let m := (∑ j ∈ range n, x j)/n
    (∑ j ∈ range n, (x j-m)^2)/n = (∑ j ∈ range n, x j^2)/n - m^2 := by
  intro m
  have nn : (n:ℝ) ≠ 0 := by positivity
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,card_range,nsmul_eq_mul,m]
  field_simp
  ring

/-- Bias of the variance with the simulation count in the divisor.
    This concerns repeated placebo draws on a fixed panel. -/
theorem expected (ind : iIndepFun X P) (h : ∀ j, MemLp (X j) 2 P)
    (m v : ℝ) (mean : ∀ j, ∫ w, X j w ∂P = m) (var : ∀ j, Var[X j;P] = v)
    (n : ℕ) (hn : 0 < n) :
    ∫ w, spread X n w ∂P = (1-1/(n:ℝ))*v := by
  have nn : (n:ℝ) ≠ 0 := by positivity
  let S := fun w => ∑ j ∈ range n, X j w
  have hs : MemLp S 2 P := memLp_finsetSum _ fun i _ => h i
  have vs : Var[S;P] = n*v := by
    rw [show S = ∑ j ∈ range n, X j by ext; simp [S,Finset.sum_apply],
      IndepFun.variance_sum (fun i _ => h i) (fun i _ j _ ne => ind.indepFun ne)]
    simp [var]
  have es : ∫ w, S w ∂P = n*m := by
    unfold S
    rw [integral_finsetSum _ fun j _ => (h j).integrable (by norm_num)]
    simp [mean]
  have ss : ∫ w, S w^2 ∂P = n*v+(n*m)^2 := by
    rw [variance_eq_sub hs,es] at vs
    simp only [Pi.pow_apply] at vs
    exact sub_eq_iff_eq_add.mp vs
  have q (j) : ∫ w, X j w^2 ∂P = v+m^2 := by
    have a := var j
    rw [variance_eq_sub (h j),mean] at a
    simp only [Pi.pow_apply] at a
    exact sub_eq_iff_eq_add.mp a
  have t : Integrable (fun w => ∑ j ∈ range n, X j w^2) P :=
    integrable_finsetSum _ fun i _ => (h i).integrable_sq
  unfold spread
  simp_rw [div_pow]
  rw [integral_sub (t.div_const _) (hs.integrable_sq.div_const _),integral_div,integral_div,
    integral_finsetSum _ fun i _ => (h i).integrable_sq]
  simp only [q,ss,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

theorem limit (ind : iIndepFun X P) (idn : ∀ j, IdentDistrib (X j) (X 0) P P)
    (h : MemLp (X 0) 2 P) :
    ∀ᵐ w ∂P, Tendsto (fun n => Real.sqrt (spread X n w)) atTop (𝓝 (Real.sqrt Var[X 0;P])) := by
  have l := Ratio.average ind idn (f:=fun x => x^2) (by fun_prop) h.integrable_sq
  have m := Ratio.average ind idn (f:=id) measurable_id (h.integrable (by norm_num))
  rw [variance_eq_sub h]
  filter_upwards [l,m] with w a b
  exact (a.sub (b.pow 2)).sqrt

omit [IsProbabilityMeasure P] in
/-- Independent errors of equal variance on a fixed panel. The variance
    penalty factors into one unit and one time concentration. -/
theorem fixedVariance {I T : Type*} [Fintype I] [Fintype T]
    (d : I → ℝ) (p : T → ℝ) (e : I × T → Ω → ℝ)
    (ind : iIndepFun e P) (h : ∀ j, MemLp (e j) 2 P)
    (v : ℝ) (var : ∀ j, Var[e j;P] = v) :
    Var[fun w => ∑ i, ∑ t, d i*p t*e (i,t) w;P] =
      v*(∑ i, d i^2)*(∑ t, p t^2) := by
  let Z := fun j : I × T => fun w => d j.1*p j.2*e j w
  have hz (j) : MemLp (Z j) 2 P := (h j).const_mul _
  have eq : (fun w => ∑ i, ∑ t, d i*p t*e (i,t) w) = ∑ j, Z j := by
    ext w
    simp [Finset.sum_apply,Fintype.sum_prod_type,Z]
  rw [eq,IndepFun.variance_sum (fun j _ => hz j),Fintype.sum_prod_type]
  · simp only [Z,variance_const_mul,var,mul_pow,← sum_mul,← mul_sum]
    ring
  · exact fun i _ j _ ne => (ind.indepFun ne).comp
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)

end
end TopicsSampling.Donor
