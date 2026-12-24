module
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace TopicsSampling.Benchmark
noncomputable section

/-- The estimates are compared to a fixed reference. There is no
    independence requirement for the finite-sample decomposition. -/
theorem mse {I : Type*} [Fintype I] (x : I → ℝ) (μ θ : ℝ)
    (mean : ∑ i, x i = (Fintype.card I : ℝ)*μ) :
    ∑ i, (x i-θ)^2 =
      ∑ i, (x i-μ)^2+(Fintype.card I : ℝ)*(μ-θ)^2 := by
  simp only [sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem ten (x : Fin 10 → ℝ) (μ θ : ℝ) (mean : ∑ i, x i = 10*μ) :
    (∑ i, (x i-θ)^2)/10 = (μ-θ)^2+(9/10)*((∑ i, (x i-μ)^2)/9) := by
  rw [mse x μ θ (by simpa using mean)]
  norm_num
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A simulated indicator has variance p(1-p). -/
theorem binary {X : Ω → ℝ} (i : MemLp X 2 P)
    (h : ∀ᵐ w ∂P, X w = 0 ∨ X w = 1) :
    Var[X;P] = (∫ w, X w ∂P)*(1-∫ w, X w ∂P) := by
  have eq : X ^ 2 =ᵐ[P] X := by
    filter_upwards [h] with w hw
    rcases hw with a | a <;> simp [a]
  rw [variance_eq_sub i,integral_congr_ae eq]
  ring

/-- For paired draws allow arbitrary cross-arm dependence. C measures
    cross-arm covariance. Independent streams have C = 0. -/
theorem contrast {X Y : Ω → ℝ} (i : MemLp X 2 P) (j : MemLp Y 2 P)
    (h : ∀ᵐ w ∂P, X w = 0 ∨ X w = 1) (g : ∀ᵐ w ∂P, Y w = 0 ∨ Y w = 1) :
    let p := ∫ w, X w ∂P
    let q := ∫ w, Y w ∂P
    Var[X-Y;P] = p*(1-p)+q*(1-q)-2*cov[X,Y;P] := by
  intro p q
  rw [variance_sub i j,binary i h,binary j g]
  unfold p q
  ring

/-- Fixed training, independent prediction batches. Sampling the data
    and retraining would introduce another source of variance. -/
theorem integration {I : Type*} [Fintype I] (X : I → Ω → ℝ)
    (i : ∀ k, MemLp (X k) 2 P) (h : Pairwise fun j k => IndepFun (X j) (X k) P)
    (v : ℝ) (common : ∀ k, Var[X k;P] = v) :
    Var[fun w => (∑ k, X k w)/(Fintype.card I : ℝ);P] = v/(Fintype.card I : ℝ) := by
  simp_rw [div_eq_mul_inv]
  have diag (j : I) : ∑ k, cov[X j,X k;P] = v := by
    rw [sum_eq_single j,covariance_self (i j).aemeasurable,common]
    · exact fun k _ ne => (h ne.symm).covariance_eq_zero (i j) (i k)
    · simp
  rw [variance_mul_const,variance_fun_sum i]
  simp only [diag,sum_const,card_univ,nsmul_eq_mul]
  by_cases z : (Fintype.card I : ℝ) = 0
  · simp [z]
  field_simp

end
end TopicsSampling.Benchmark
