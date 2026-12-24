module
public import TopicsSampling.EntropyLimit

@[expose] public section
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace TopicsSampling.Entropy
open OverlapLimit

variable {G : Type*} [Fintype G] (L : Submodule ℝ (G → ℝ))

noncomputable def share (r : Mass G) := ∑ j, r j true
noncomputable def target (r m : Mass G) :=
  (∑ j, r j true * (m j true - m j false)) / share r
noncomputable def estimate (R W : Mass G) :=
  (∑ j, (W j true - exp (fit L R j) * W j false)) / share R

theorem balance {r : Mass G} (pos : Positive r) {v : G → ℝ} (hv : v ∈ L) :
    ∑ j, r j false * exp (fit L r j) * v j = ∑ j, r j true * v j := by
  have h := (solution L pos).2.1 v hv
  simpa only [sub_mul,sum_sub_distrib,sub_eq_zero] using h

theorem mass {r : Mass G} (pos : Positive r) (one : (1 : G → ℝ) ∈ L) :
    ∑ j, r j false * exp (fit L r j) = share r := by
  simpa [share] using balance L pos one

/-- The population contrast under a correct logit or a control mean
    in the balance span. The treated conditional mean is unrestricted. -/
theorem eitherModel {r m : Mass G} (pos : Positive r)
    (model : logit r ∈ L ∨ (fun j => m j false) ∈ L) :
    estimate L r (fun j t => r j t * m j t) = target r m := by
  have h : ∑ j, exp (fit L r j) * (r j false * m j false) = ∑ j, r j true * m j false := by
    rcases model with hp|hy
    · apply sum_congr rfl
      intro j _
      rw [correct L pos hp j,← mul_assoc,div_mul_cancel₀ _ (pos j false).ne']
    · rw [← balance L pos hy]
      exact sum_congr rfl fun _ _ => by ring
  simp only [estimate,target,mul_sub,sum_sub_distrib,h]

theorem probabilityLimit [Nonempty G] {r m : Mass G} (pos : Positive r)
    (model : logit r ∈ L ∨ (fun j => m j false) ∈ L)
    (R W : ℕ → Mass G) (hr : Tendsto R atTop (𝓝 r))
    (hw : ∀ j t, Tendsto (fun n => W n j t) atTop (𝓝 (r j t*m j t))) :
    Tendsto (fun n => estimate L (R n) (W n)) atTop (𝓝 (target r m)) := by
  rw [← eitherModel L pos model]
  have nz : 0 < share r := sum_pos (fun j _ => pos j true) univ_nonempty
  refine Tendsto.div (tendsto_finsetSum univ fun j _ => ?_)
    (tendsto_finsetSum univ fun j _ => eval hr j true) nz.ne'
  have h := tendsto_pi_nhds.mp ((continuousFit L pos).tendsto.comp hr) j
  exact (hw j true).sub (((Real.continuous_exp.tendsto _).comp h).mul (hw j false))

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [DecidableEq G] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → S} {g : S → G} {d : S → Bool} {y : S → ℝ}
    {Y : Bool → S → ℝ} {r m : Mass G}

/-- Strong consistency for the actual tilt computed on the same iid
    observations. Empty cells can occur only finitely often a.s. -/
theorem iid [Nonempty G] (h : Design P (X 0) g d y Y r m)
    (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hd : ∀ j t, Measurable (indicator g d j t)) (hy : Measurable y)
    (iy : Integrable (y ∘ X 0) P)
    (model : logit r ∈ L ∨ (fun j => m j false) ∈ L) :
    ∀ᵐ ω ∂P,
      let R := fun n j t => Ratio.avg X (indicator g d j t) n ω
      let W := fun n j t => Ratio.avg X (response g d y j t) n ω
      (∀ᶠ n in atTop, Positive (R n) ∧ Balanced L (R n) (fit L (R n))) ∧
      Tendsto (fun n => estimate L (R n) (W n)) atTop (𝓝 (target r m)) := by
  filter_upwards [cellLaws ind idn g d y hd hy iy r m h.mass (observedMean h)] with ω hw
  intro R W
  have hr : Tendsto R atTop (𝓝 r) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun t => (hw j t).1
  refine ⟨?_,probabilityLimit L h.positive model R W hr fun j t => (hw j t).2⟩
  filter_upwards [interior hr h.positive] with n hn
  exact ⟨hn,(solution L hn).2.1⟩

end TopicsSampling.Entropy
