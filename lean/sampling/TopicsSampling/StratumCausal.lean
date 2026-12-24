module
public import TopicsSampling.OverlapLimit

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

namespace TopicsSampling.OverlapLimit
variable {S G Ω : Type*} [DecidableEq G] [Fintype G]
    [MeasurableSpace Ω] {P : Measure Ω}

noncomputable def part (g : S → G) (j : G) (s : S) : ℝ := if g s = j then 1 else 0

/-- r is the joint probability of stratum and arm. m is the potential
    mean given just the stratum. The last line imposes conditional mean
    exchangeability only for the potential observed in that arm. -/
structure Design (P : Measure Ω) (X : Ω → S) (g : S → G) (d : S → Bool) (y : S → ℝ)
    (Y : Bool → S → ℝ) (r m : G → Bool → ℝ) : Prop where
  observed : ∀ᵐ ω ∂P, y (X ω) = Y (d (X ω)) (X ω)
  mass : ∀ j t, ∫ ω, indicator g d j t (X ω) ∂P = r j t
  positive : ∀ j t, 0 < r j t
  moment : ∀ j t, Integrable (fun ω => part g j (X ω) * Y t (X ω)) P
  mean : ∀ j t, ∫ ω, part g j (X ω) * Y t (X ω) ∂P = size r j * m j t
  exchange : ∀ j t, ∫ ω, response g d (Y t) j t (X ω) ∂P = r j t * m j t

variable {g : S → G} {d : S → Bool} {y : S → ℝ}
    {Y : Bool → S → ℝ} {r m : G → Bool → ℝ} {Z : Ω → S}

omit [Fintype G] in
theorem observedMean (h : Design P Z g d y Y r m) (j : G) (t : Bool) :
    ∫ ω, response g d y j t (Z ω) ∂P = r j t * m j t := by
  rw [← h.exchange j t]
  apply integral_congr_ae
  filter_upwards [h.observed] with ω he
  by_cases ht : d (Z ω) = t <;> simp [response,indicator,he,ht]

theorem causal (h : Design P Z g d y Y r m) :
    adjust r m = ∫ ω, Y true (Z ω)-Y false (Z ω) ∂P := by
  have e (ω : Ω) : Y true (Z ω)-Y false (Z ω) =
      ∑ j, (part g j (Z ω)*Y true (Z ω)-part g j (Z ω)*Y false (Z ω)) := by
    simp [part,ite_mul,sum_sub_distrib]
  simp_rw [e]
  rw [integral_finsetSum (f := fun j ω => part g j (Z ω)*Y true (Z ω)-part g j (Z ω)*Y false (Z ω)) univ (fun j _ => (h.moment j true).sub (h.moment j false))]
  apply sum_congr rfl
  intro j _
  rw [integral_sub (h.moment j true) (h.moment j false),h.mean,h.mean,gap,mul_sub]

/-- Weight the observed outcome in arm t by the reciprocal of that
    arm's true probability within the observed stratum. -/
noncomputable def ipw (g : S → G) (d : S → Bool) (y : S → ℝ)
    (r : G → Bool → ℝ) (t : Bool) (s : S) :=
  if d s = t then y s * (size r (g s) / r (g s) t) else 0

theorem ipwMean (h : Design P Z g d y Y r m)
    (iy : ∀ j t, Integrable (response g d y j t ∘ Z) P) (t : Bool) :
    ∫ ω, ipw g d y r t (Z ω) ∂P = ∑ j, size r j * m j t := by
  have e (ω : Ω) : ipw g d y r t (Z ω) =
      ∑ j, response g d y j t (Z ω) * (size r j / r j t) := by
    rw [sum_eq_single (g (Z ω))]
    · simp [ipw,response,indicator,ite_mul]
    · intro j _ hj
      simp [response,indicator,Ne.symm hj]
    · simp
  simp_rw [e]
  rw [integral_finsetSum (f := fun j ω => response g d y j t (Z ω) * (size r j / r j t)) univ (fun j _ => (iy j t).mul_const (size r j/r j t))]
  apply sum_congr rfl
  intro j _
  simp only [integral_mul_const,observedMean h]
  have nz := (h.positive j t).ne'
  field_simp

variable [MeasurableSpace S] [IsProbabilityMeasure P] {X : ℕ → Ω → S}

theorem estimands [Nonempty G] (h : Design P (X 0) g d y Y r m)
    (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hd : ∀ j t, Measurable (indicator g d j t)) (hy : Measurable y)
    (iy : Integrable (y ∘ X 0) P) :
    ∀ᵐ ω ∂P,
      let R := fun n j t => Ratio.avg X (indicator g d j t) n ω
      let M := fun n j t => Ratio.fit X (response g d y j t) (indicator g d j t) n ω
      (∀ᶠ n in atTop, ∀ j t, 0 < R n j t) ∧
      Tendsto (fun n => adjust (R n) (M n)) atTop
        (𝓝 (∫ v, Y true (X 0 v)-Y false (X 0 v) ∂P)) ∧
      Tendsto (fun n => pool (R n) (M n)) atTop (𝓝 (pool r m)) := by
  rw [← causal h]
  exact limits ind ident g d y hd hy iy r m h.positive h.mass (observedMean h)

end TopicsSampling.OverlapLimit
