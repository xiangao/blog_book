module
public import TopicsSampling.Ratio

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TopicsSampling.History
open TopicsSampling.Ratio

variable {Ω S L : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {X : ℕ → Ω → S}

/-- A fixed pair of actions with a finite intermediate history. The
    entries b,w,v are indicators of following the first action, also
    reaching history l, and following both actions at that history.
    y(l) is the endpoint times v(l). List only reachable histories.
    Both regressions can use the same iid sample of entire trajectories. -/
theorem standardize [Fintype L] (ind : iIndepFun X P)
    (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (b : S → ℝ) (w v y : L → S → ℝ)
    (mb : Measurable b) (mw : ∀ l, Measurable (w l))
    (mv : ∀ l, Measurable (v l)) (my : ∀ l, Measurable (y l))
    (ib : Integrable (b ∘ X 0) P) (iw : ∀ l, Integrable (w l ∘ X 0) P)
    (iv : ∀ l, Integrable (v l ∘ X 0) P) (iy : ∀ l, Integrable (y l ∘ X 0) P)
    (p : ℝ) (q d m : L → ℝ) (pos : 0 < p) (cover : ∀ l, 0 < d l)
    (first : ∫ ω, b (X 0 ω) ∂P = p)
    (law : ∀ l, ∫ ω, w l (X 0 ω) ∂P = p*q l)
    (both : ∀ l, ∫ ω, v l (X 0 ω) ∂P = d l)
    (target : ∀ l, ∫ ω, y l (X 0 ω) ∂P = d l*m l) :
    ∀ᵐ ω ∂P, (∀ᶠ n in atTop, ∀ l, 0 < avg X (v l) n ω) ∧
      Tendsto (fun n => ∑ l, fit X (w l) b n ω * fit X (y l) (v l) n ω)
        atTop (𝓝 (∑ l, q l*m l)) := by
  filter_upwards [ae_all_iff.mpr fun l => consistent ind idn (mw l) mb
    (iw l) ib pos first (law l), ae_all_iff.mpr fun l => consistent ind idn
    (my l) (mv l) (iy l) (iv l) (cover l) (both l) (target l)] with ω a r
  exact ⟨eventually_all.mpr fun l => (r l).1,
    tendsto_finsetSum _ fun l _ => (a l).2.mul (r l).2⟩

/-- Condition on fitted parameters. Simulations may share all random
    numbers across regimes. Independence is between replicate pairs. -/
theorem paired (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    {f g : S → ℝ} (mf : Measurable f) (mg : Measurable g)
    (i : Integrable (f ∘ X 0) P) (j : Integrable (g ∘ X 0) P) :
    ∀ᵐ w ∂P, Tendsto (fun n => avg X f n w - avg X g n w) atTop
      (𝓝 ((∫ w, f (X 0 w) ∂P) - ∫ w, g (X 0 w) ∂P)) := by
  filter_upwards [average ind idn mf i,average ind idn mg j] with w a b
  exact a.sub b

end TopicsSampling.History
