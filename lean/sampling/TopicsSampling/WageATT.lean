module
public import TopicsSampling.WageTest
public import TopicsSampling.EntropyScore

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TopicsSampling.Wage
open Entropy
noncomputable section
variable {G : Type*} [Fintype G]

abbrev Index (G : Type*) := G × Bool × Bool

/-- The two bits select arm and outcome total (true) or count (false). -/
def stack (H K : Mass G) : Index G → ℝ :=
  fun z => if z.2.2 then K z.1 z.2.1 else H z.1 z.2.1

def pop (r m : Mass G) := stack r (fun j t => r j t * m j t)
def denom : Index G → ℝ := fun z => if z.2.1 && !z.2.2 then 1 else 0
def odds (r : Mass G) (j : G) := r j true / r j false
def control (m : Mass G) (j : G) := m j false
def coef (w v : G → ℝ) : Index G → ℝ :=
  fun z => (if z.2.1 then 1 else -w z.1) * (if z.2.2 then 1 else -v z.1)

theorem numeratorForm (H K : Mass G) (w v : G → ℝ) :
    coef w v ⬝ᵥ stack H K = ∑ j, (K j true - H j true * v j -
      w j * (K j false - H j false * v j)) := by
  simp only [dotProduct,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  simp [coef,stack]
  ring

theorem denomForm (H K : Mass G) : denom ⬝ᵥ stack H K = share H := by
  simp [dotProduct,Fintype.sum_prod_type,denom,stack,share]

theorem drift [Nonempty G] {r : Mass G} (pos : Positive r) (m : Mass G) (w v : G → ℝ) :
    (coef w v - target r m • denom) ⬝ᵥ pop r m =
    ∑ j, r j false * (w j-odds r j) * (v j-control m j) := by
  rw [pop,sub_dotProduct,smul_dotProduct,smul_eq_mul,denomForm,numeratorForm,
      target,div_mul_cancel₀ _ (sharePos pos).ne',← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [odds,control]
  field_simp [(pos j false).ne']
  ring

theorem gradient [Nonempty G] (r m H K : Mass G) :
    ((coef (odds r) (control m) - target r m • denom) ⬝ᵥ stack H K) / share r =
      derivative r m H K := by
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,numeratorForm,denomForm,share,mul_sum,
    ← sum_sub_distrib,derivative]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  unfold odds control
  ring

theorem eitherModel [Nonempty G] {r : Mass G} (pos : Positive r) (m : Mass G) (w v : G → ℝ)
    (correct : ∀ j, w j = odds r j ∨ v j = control m j) :
    coef w v ⬝ᵥ pop r m = target r m * (denom ⬝ᵥ pop r m) := by
  have h := drift pos m w v
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at h
  rw [← sub_eq_zero,h]
  apply sum_eq_zero
  intro j _
  rcases correct j with e|e <;> simp [e]

def record [DecidableEq G] (j : G) (a : Bool) (y : ℝ) :=
  let H := fun (g : G) (t : Bool) => if g = j ∧ t = a then (1:ℝ) else 0
  stack H (fun g t => y * H g t)

theorem observation [DecidableEq G] (j : G) (a : Bool) (y : ℝ) (w v : G → ℝ) :
    denom ⬝ᵥ record j a y = (if a then 1 else 0) ∧
    coef w v ⬝ᵥ record j a y = (if a then 1 else -w j) * (y-v j) := by
  unfold record
  dsimp only
  rw [denomForm,numeratorForm]
  constructor
  · cases a <;> simp [share]
  rw [sum_eq_single j]
  · cases a <;> simp
  · intro i _ ne; simp [ne]
  · simp

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty G]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
  {Z : Index G → S → ℝ} {W V : ℕ → Ω → G → ℝ} {w v : G → ℝ} {r m : Mass G}

omit [Fintype G] [Nonempty G] [IsProbabilityMeasure P] in
theorem fittedCoef
    (cw : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 w))
    (cv : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 v)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => coef (W n ω) (V n ω)) atTop (𝓝 (coef w v)) := by
  filter_upwards [cw,cv] with ω a b
  apply tendsto_pi_nhds.mpr
  rintro ⟨j,t,u⟩
  have x := tendsto_pi_nhds.mp a j
  have y := tendsto_pi_nhds.mp b j
  cases t <;> cases u <;> simp only [coef,Bool.false_eq_true,↓reduceIte,one_mul,mul_one]
  · exact x.neg.mul y.neg
  · exact x.neg
  · exact y.neg
  · exact tendsto_const_nhds

theorem robust (h : Sample P X Z (pop r m)) (pos : Positive r)
    (cw : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 w))
    (cv : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 v))
    (correct : ∀ j, w j = odds r j ∨ v j = control m j) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      fitted X Z (fun i s => coef (W i s) (V i s)) denom n ω) atTop (𝓝 (target r m)) :=
  consistent h (fittedCoef cw cv) (by rw [pop,denomForm];exact sharePos pos)
    (eitherModel pos m w v correct)

set_option maxHeartbeats 800000 in
/-- Strong version of the product-rate condition. The stratum
    index may include a fixed finite-valued iid fold label. -/
theorem inference (h : Sample P X Z (pop r m)) (pos : Positive r)
    (mw : ∀ n, AEMeasurable (W n) P) (mv : ∀ n, AEMeasurable (V n) P)
    (cw : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 (odds r)))
    (cv : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (control m)))
    (rate : ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n : ℕ =>
      Real.sqrt n * ((W n ω j - odds r j)*(V n ω j-control m j))) atTop (𝓝 0))
    (pv : 0 < Var[fun ω =>
      value Z (coef (odds r) (control m) - target r m • denom) (X 0 ω); P]) :
    TendstoInDistribution (test X Z (fun n ω => coef (W n ω) (V n ω)) denom (target r m))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  refine student h ?_ (fittedCoef cw cv) (by rw [pop,denomForm];exact sharePos pos)
    (eitherModel pos m _ _ (fun _ => Or.inl rfl)) ?_ pv
  · intro n
    refine aemeasurable_pi_iff.mpr ?_
    rintro ⟨j,t,u⟩
    have a := aemeasurable_pi_iff.mp (mw n) j
    have b := aemeasurable_pi_iff.mp (mv n) j
    cases t <;> cases u <;> simp only [coef,Bool.false_eq_true,↓reduceIte,one_mul,mul_one]
    · exact a.neg.mul b.neg
    · exact a.neg
    · exact b.neg
    · exact aemeasurable_const
  filter_upwards [rate] with ω l
  simp_rw [drift pos,mul_sum]
  rw [← sum_const_zero (s := (univ : Finset G)) (M := ℝ)]
  apply tendsto_finsetSum
  intro j _
  have p := (l j).const_mul (r j false)
  rw [mul_zero] at p
  exact p.congr fun n => by ring

end
end TopicsSampling.Wage
