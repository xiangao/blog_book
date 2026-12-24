import TopicsLean.MethodsBase
import TopicsLean.Targets

namespace TopicsLean.OneStep
open Real Finset Filter TopicsLean.Targets
open scoped Topology
open CausalEconometrics.GMethods

variable {I : Type*} [Fintype I]

/-- Chapter 27. Strict interior probabilities at each finite index
    need not imply a uniform lower bound. Fix the assignment shock. -/
theorem assignment (w u : ℝ) :
    0 < 1/(1+exp (log (w^2+0.01)+u)) ∧
    1/(1+exp (log (w^2+0.01)+u)) < 1 ∧
    1/(1+exp (log (w^2+0.01)+u)) = 1/(1+(w^2+0.01)*exp u) := by
  rw [exp_add,exp_log (by positivity : 0 < w^2+0.01)]
  exact ⟨by positivity,one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1)
    (by linarith [show 0 < (w^2+0.01)*exp u by positivity]) |>.trans_eq (by norm_num),rfl⟩

theorem noFloor (u : ℝ) (c : ℝ) (hc : 0 < c) :
    ∃ w : ℝ, 1/(1+exp (log (w^2+0.01)+u)) < c := by
  refine ⟨√(1/(c*exp u)),?_⟩
  rw [(assignment _ _).2.2,sq_sqrt (by positivity),div_lt_iff₀ (by positivity)]
  have h : c*(1/(c*exp u))*exp u = 1 := by field_simp
  nlinarith only [h,hc,mul_pos hc (exp_pos u)]

/-- The fitted univariate fluctuation in one arm. The logit score
    applies to a rescaled continuous outcome as well as a binary one. -/
theorem targeted (w y off h : I → ℝ) (e a b : ℝ)
    (fit : IsLocalMax (fun t => ∑ i, w i*(y i*(off i+t*h i) -
      log (1+exp (off i+t*h i)))) e) :
    ∑ i, w i*h i*((a+b*y i) -
      (a+b*(exp (off i+e*h i)/(1+exp (off i+e*h i))))) = 0 := by
  have zero := fit.hasDerivAt_eq_zero (targetingScore w y off h e)
  rw [← mul_zero b,← zero,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem empirical (q d y e a b : I → ℝ) (ψ : ℝ)
    (mass : ∑ i, q i = 1) (plug : ψ = ∑ i, q i*(a i-b i))
    (treated : ∑ i, q i*(d i*(y i-a i)/e i) = 0)
    (control : ∑ i, q i*((1-d i)*(y i-b i)/(1-e i)) = 0) :
    ∑ i, q i*(score (d i) (e i) (y i) (y i) (a i) (b i)-ψ) = 0 := by
  unfold score
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,mass,one_mul] at *
  linarith

/-- A fitted function held fixed across population and validation sums.
    Separate drift, oracle empirical variation, nuisance empirical variation,
    and imperfect targeting. -/
theorem expansion (q r f g : I → ℝ) (estimate target : ℝ) :
    estimate-target =
    (∑ i, (r i-q i)*f i) + (∑ i, (r i-q i)*(g i-f i)) +
    ((∑ i, q i*g i)-target) + (estimate-∑ i, r i*g i) := by
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  ring

theorem drift (q p e u v a b : I → ℝ) (he : ∀ i, 0 < e i ∧ e i < 1) :
    (∑ i, q i*score (p i) (e i) (u i) (v i) (a i) (b i)) -
    (∑ i, q i*(u i-v i)) =
    ∑ i, q i*(e i-p i)*((a i-u i)/e i+(b i-v i)/(1-e i)) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub,Targets.remainder _ _ _ _ _ _ (he i).1 (he i).2,mul_assoc]

/-- Chapter 32. Differentiate q * N / D along a probability path.
    q is cell mass, D treated cell mass, N the treated outcome total.
    Subtract ψ times the derivative of total mass when centering. -/
theorem path (q D N : I → ℝ → ℝ) (a b c : I → ℝ) (ψ : ℝ)
    (dq : ∀ i, HasDerivAt (q i) (a i) 0)
    (dD : ∀ i, HasDerivAt (D i) (b i) 0)
    (dN : ∀ i, HasDerivAt (N i) (c i) 0)
    (pos : ∀ i, 0 < D i 0) (zero : ∑ i, a i = 0) :
    HasDerivAt (fun t => ∑ i, q i t*(N i t / D i t))
      (∑ i, (a i*(N i 0 / D i 0-ψ)+q i 0/D i 0*(c i-b i*(N i 0/D i 0)))) 0 := by
  have h := fun i => (dq i).mul ((dN i).div (dD i) (pos i).ne')
  have eq (i : I) :
      a i*(N i 0 / D i 0-ψ)+q i 0/D i 0*(c i-b i*(N i 0/D i 0)) =
      a i*(N i 0/D i 0)+q i 0*((c i*D i 0-N i 0*b i)/D i 0^2) - a i*ψ := by
    field_simp [(pos i).ne']
    ring
  simp_rw [eq]
  rw [sum_sub_distrib,← sum_mul,zero,zero_mul,sub_zero]
  exact HasDerivAt.sum (fun i _ => h i)

theorem corrected (p e u a : ℝ) (he : 0 < e) :
    (a-u)+p*(u-a)/e = (e-p)*(a-u)/e := by field_simp; ring

/-- Finite-law product bound with a common positive fitted propensity floor. -/
theorem bound (q x y e : I → ℝ) (c : ℝ) (hc : 0 < c)
    (mass : ∀ i, 0 ≤ q i) (floor : ∀ i, c ≤ e i) :
    c^2 * (∑ i, q i*x i*y i/e i)^2 ≤ (∑ i, q i*(x i)^2) * ∑ i, q i*(y i)^2 := by
  rw [← mul_pow, mul_sum]
  have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul (r:=fun i => c*(q i*x i*y i/e i))
    (f:=fun i => q i*x i^2) (g:=fun i => q i*(c*y i/e i)^2)
    univ (fun i _ => mul_nonneg (mass i) (sq_nonneg _))
    (fun i _ => mul_nonneg (mass i) (sq_nonneg _)) (fun i _ => by ring)
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (sum_nonneg fun i _ =>
    mul_nonneg (mass i) (sq_nonneg _)))
  intro i _
  apply mul_le_mul_of_nonneg_left _ (mass i)
  have pos := hc.trans_le (floor i)
  rw [div_pow,mul_pow,div_le_iff₀ (by positivity),mul_comm (y i^2)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (floor i) _) (sq_nonneg _)

/-- Apply the bound on a sequence of fitted functions. a,b are L²
    errors. The product rate is explicit. This is deterministic. -/
theorem rate (r a b scale : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (bound : ∀ n, c^2 * r n^2 ≤ a n^2*b n^2)
    (product : Tendsto (fun n => scale n*(a n*b n)) atTop (𝓝 0)) :
    Tendsto (fun n => scale n*r n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun n => abs_nonneg _) ?_ (show
    Tendsto (fun n => |scale n*(a n*b n)|/c) atTop (𝓝 0) by
      simpa using product.abs.div_const c)
  intro n
  rw [Function.comp_apply,le_div_iff₀ hc,← abs_of_pos hc,← abs_mul,sq_le_sq.symm]
  convert mul_le_mul_of_nonneg_left (bound n) (sq_nonneg (scale n)) using 1 <;> ring_nf

/-- Binary partially linear score under heterogeneous conditional means.
    At the true marginal regressions the weight is p(1-p). -/
theorem plr (p u v θ : ℝ) :
    let l := p*u+(1-p)*v
    p*(u-l-θ*(1-p))*(1-p)+(1-p)*(v-l-θ*(0-p))*(0-p) =
    p*(1-p)*(u-v-θ) := by dsimp;ring

theorem solution (w τ : I → ℝ) (θ : ℝ) (pos : 0 < ∑ i, w i)
    (score : ∑ i, w i*(τ i-θ) = 0) :
    θ = (∑ i, w i*τ i)/(∑ i, w i) := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at score
  rw [eq_div_iff pos.ne',mul_comm]
  exact (sub_eq_zero.mp score).symm

theorem influenceScale (s : I → ℝ) (j : ℝ) :
    ∑ i, (-s i/j)^2 = (∑ i, (s i)^2)/j^2 := by
  simp only [div_pow,neg_sq,sum_div]

end TopicsLean.OneStep
