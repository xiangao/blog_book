import TopicsLean.OutcomeWeights
import TopicsLean.Chow

open Matrix EconometricsGuide.OLS Finset MeasureTheory
open scoped Matrix
namespace TopicsLean.LinFit

variable {I K : Type*} [Fintype I] [Fintype K]

def design (X : Matrix I K ℝ) := OutcomeWeights.addD X (fun _ => 1)
def select (d : I → Bool) (t : Bool) (y : I → ℝ) := fun i => if d i = t then y i else 0
def arm (X : Matrix I K ℝ) (d : I → Bool) (t : Bool) : Matrix I (Option K) ℝ :=
  fun i k => if d i = t then design X i k else 0

def best (X : Matrix I K ℝ) (d : I → Bool) (y : I → ℝ) (t : Bool) (a : Option K → ℝ) :=
  ∀ c, ssr (arm X d t) (select d t y) a ≤ ssr (arm X d t) (select d t y) c

def loss (X : Matrix I K ℝ) (d : I → Bool) (y : I → ℝ) (a b : Option K → ℝ) :=
  ∑ i, (y i - ((design X *ᵥ a) i + if d i then (design X *ᵥ b) i else 0))^2

omit [Fintype I] in
theorem predict (X : Matrix I K ℝ) (d : I → Bool) (t : Bool) (a : Option K → ℝ) (i : I) :
    (arm X d t *ᵥ a) i = if d i = t then (design X *ᵥ a) i else 0 := by
  by_cases h : d i = t <;> simp [Matrix.mulVec,arm,h,dotProduct]

theorem separate (X : Matrix I K ℝ) (d : I → Bool) (y : I → ℝ) (a b : Option K → ℝ) :
    (∀ u v, loss X d y a b ≤ loss X d y u v) ↔
      best X d y false a ∧ best X d y true (a+b) := by
  have eq (u v : Option K → ℝ) : loss X d y u v =
      ssr (arm X d false) (select d false y) u + ssr (arm X d true) (select d true y) (u+v) := by
    simp only [loss,ssr,dotProduct,Pi.sub_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [predict,predict,mulVec_add]
    cases hd : d i <;> simp [select,hd,sq]
  simp only [eq]
  exact Chow.interacted (ssr (arm X d false) (select d false y))
    (ssr (arm X d true) (select d true y)) a b

/-- Centering is with respect to the target covariate distribution. -/
theorem average (X : Matrix I K ℝ) (q : I → ℝ)
    (mass : ∑ i, q i = 1) (center : ∀ k, ∑ i, q i*X i k = 0) (a : Option K → ℝ) :
    ∑ i, q i * (design X *ᵥ a) i = a none := by
  rw [design,OutcomeWeights.predict]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one,mul_add,sum_add_distrib,
    ← sum_mul,mass,one_mul,Matrix.mulVec,dotProduct,mul_sum,← mul_assoc]
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset K))]
  simp [← sum_mul,center]

theorem interaction (X : Matrix I K ℝ) (q : I → ℝ)
    (mass : ∑ i, q i = 1) (center : ∀ k, ∑ i, q i*X i k = 0) (a b : Option K → ℝ) :
    ∑ i, q i * ((design X *ᵥ (a+b)) i - (design X *ᵥ a) i) = b none := by
  simp only [mulVec_add,Pi.add_apply,add_sub_cancel_left]
  exact average _ _ mass center b

theorem residual (X : Matrix I K ℝ) (d : I → Bool) (y : I → ℝ)
    (t : Bool) (a : Option K → ℝ) (fit : best X d y t a) :
    ∑ i, (if d i = t then y i - (design X *ᵥ a) i else 0) = 0 := by
  have h := congrFun ((minimizesSSR_iff_normal _ _ _).mp fit) none
  have eq := sub_eq_zero.mpr h.symm
  simp only [mulVec,dotProduct,transpose_apply,← sum_sub_distrib] at eq
  refine Eq.trans (sum_congr rfl fun i _ => ?_) eq
  change _ = arm X d t i none * select d t y i - arm X d t i none * (arm X d t *ᵥ a) i
  rw [predict]
  cases hd : d i <;> cases t <;> simp [arm,design,OutcomeWeights.addD,select,hd]

/-- Replace the model prediction for each factual observation with the
    observed outcome, keeping the opposite arm prediction. -/
theorem impute (X : Matrix I K ℝ) (d : I → Bool) (y : I → ℝ) (a b : Option K → ℝ)
    (n : ℝ) (mass : ∑ _ : I, (1:ℝ)/n = 1) (center : ∀ k, ∑ i, 1/n * X i k = 0)
    (fit : ∀ u v, loss X d y a b ≤ loss X d y u v) :
    (∑ i, ((if d i then y i else (design X *ᵥ (a+b)) i) -
      (if d i then (design X *ᵥ a) i else y i)))/n = b none := by
  obtain ⟨fc,ft⟩ := (separate X d y a b).mp fit
  have ht := residual _ _ _ _ _ ft
  have hc := residual _ _ _ _ _ fc
  have eq := interaction X _ mass center a b
  rw [← mul_sum,one_div,inv_mul_eq_div] at eq
  rw [← eq]
  congr 1
  have h := sub_eq_zero.mpr (ht.trans hc.symm)
  conv_rhs => rw [← add_zero (∑ i, ((design X *ᵥ (a+b)) i - (design X *ᵥ a) i)),← h,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases d i <;> simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [DecidableEq K]

/-- Expected coefficient at a fixed full-rank design. No independence
    or equal variance is required of the response vector. -/
theorem meanFit (Z : Matrix I K ℝ) (Y : Ω → I → ℝ) (b : Ω → K → ℝ) (β : K → ℝ)
    (rank : IsUnit (Zᵀ * Z).det)
    (mom : ∀ i, Integrable (fun ω => Y ω i) P)
    (mean : ∀ i, ∫ ω, Y ω i ∂P = (Z *ᵥ β) i)
    (fit : ∀ ω a, ssr Z (Y ω) (b ω) ≤ ssr Z (Y ω) a) (k : K) :
    Integrable (fun ω => b ω k) P ∧ (∫ ω, b ω k ∂P) = β k := by
  let A := (Zᵀ * Z)⁻¹ * Zᵀ
  have h (ω) := OutcomeWeights.row _ _ _ rank (fit ω) k
  have m (i : I) (_ : i ∈ univ) : Integrable (fun ω => A k i * Y ω i) P :=
    (mom i).const_mul _
  simp only [h]
  refine ⟨integrable_finset_sum univ m,?_⟩
  rw [integral_finset_sum univ m]
  simp only [integral_const_mul,mean]
  change (A *ᵥ (Z *ᵥ β)) k = _
  rw [mulVec_mulVec,show A * Z = 1 by unfold A; rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ rank],
    one_mulVec]

/-- Conditional on the entire realized design and assignments, assume
    correct arm-specific conditional means on that design. Centering is
    with respect to q. This targets the contrast at those same rows. -/
theorem unbiased (X : Matrix I K ℝ) (d : I → Bool) (q : I → ℝ)
    (mass : ∑ i, q i = 1) (center : ∀ k, ∑ i, q i*X i k = 0)
    (Y : Ω → I → ℝ) (a b : Ω → Option K → ℝ) (α β : Option K → ℝ)
    (rank : ∀ t, IsUnit ((arm X d t)ᵀ * (arm X d t)).det)
    (mom : ∀ i, Integrable (fun ω => Y ω i) P)
    (mean : ∀ i, ∫ ω, Y ω i ∂P = if d i then (design X *ᵥ β) i else (design X *ᵥ α) i)
    (fit : ∀ ω u v, loss X d (Y ω) (a ω) (b ω) ≤ loss X d (Y ω) u v) :
    (∫ ω, b ω none ∂P) = ∑ i, q i*((design X *ᵥ β) i - (design X *ᵥ α) i) := by
  have m (t : Bool) (i : I) : Integrable (fun ω => select d t (Y ω) i) P := by
    by_cases h : d i = t
    · simpa [select,h] using mom i
    · simp [select,h]
  have hm (t : Bool) (i : I) : (∫ ω, select d t (Y ω) i ∂P) =
      (arm X d t *ᵥ (if t then β else α)) i := by
    rw [predict]
    cases hd : d i <;> cases t <;> simp [select,hd,mean]
  have sep (ω) := (separate _ _ _ _ _).mp (fit ω)
  obtain ⟨m₀,e₀⟩ := meanFit _ _ a _ (rank false) (m false) (hm false)
    (fun ω => (sep ω).1) none
  obtain ⟨m₁,e₁⟩ := meanFit _ _ (fun ω => a ω + b ω) _ (rank true) (m true) (hm true)
    (fun ω => (sep ω).2) none
  have eq := integral_sub m₁ m₀
  rw [e₁,e₀] at eq
  simp only [mul_sub,sum_sub_distrib,average X q mass center]
  simpa using eq

end TopicsLean.LinFit
