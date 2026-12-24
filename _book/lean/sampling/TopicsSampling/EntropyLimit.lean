module
public import TopicsSampling.EntropyFit

@[expose] public section
open Real Finset Filter
open scoped Topology
namespace TopicsSampling.Entropy

variable {G : Type*} [Fintype G] (L : Submodule ℝ (G → ℝ))

open Classical in
noncomputable def fit (r : Mass G) : G → ℝ :=
  if h : Positive r then (minimum L h).choose else 0

theorem solution {r : Mass G} (pos : Positive r) :
    fit L r ∈ L ∧ Balanced L r (fit L r) ∧ loss r (fit L r) ≤ loss r 0 := by
  rw [fit,dite_eq_left pos]
  obtain ⟨h,k⟩ := (minimum L pos).choose_spec
  exact ⟨h,moment L r _ h k,k 0 L.zero_mem⟩

omit [Fintype G] in
theorem eval {α : Type*} {l : Filter α} {r : Mass G} {R : α → Mass G}
    (lim : Tendsto R l (𝓝 r)) (j : G) (t : Bool) :
    Tendsto (fun n => R n j t) l (𝓝 (r j t)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim j) t

theorem interior {α : Type*} {l : Filter α} {r : Mass G} {R : α → Mass G}
    (lim : Tendsto R l (𝓝 r)) (pos : Positive r) : ∀ᶠ n in l, Positive (R n) :=
  Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun t =>
    (eval lim j t).eventually_const_lt (pos j t)

theorem radiusLimit {r : Mass G} (pos : Positive r) {R : ℕ → Mass G}
    (lim : Tendsto R atTop (𝓝 r)) (i : G) :
    Tendsto (fun n => radius (R n) i) atTop (𝓝 (radius r i)) := by
  refine Tendsto.div (tendsto_finsetSum univ fun j _ => ?_) (eval lim i true) (pos i true).ne'
  have a := (eval lim j true).const_mul 2
  have b := eval lim j false
  have nz := (pos j false).ne'
  exact b.add (a.mul ((a.div b nz).log (div_pos (by have := pos j true; positivity)
    (pos j false)).ne').abs)

theorem continuousFit {r : Mass G} (pos : Positive r) : ContinuousAt (fit L) r := by
  apply tendsto_of_subseq_tendsto
  intro R lim
  let b := fun j => radius r j + 1
  have ev := interior lim pos
  have e : ∀ᶠ n in atTop, ∀ j, radius (R n) j < b j :=
    Filter.eventually_all.mpr fun j => (radiusLimit pos lim j).eventually_lt_const
      (show radius r j < b j by unfold b; linarith)
  have compact : IsCompact (Set.Icc (-b) b ∩ (L : Set (G → ℝ))) :=
    isCompact_Icc.inter_right L.isClosed_of_finiteDimensional
  have inside : ∀ᶠ n in atTop, fit L (R n) ∈ Set.Icc (-b) b ∩ (L : Set (G → ℝ)) := by
    filter_upwards [ev,e] with n hn he
    obtain ⟨hu,_,lo⟩ := solution L hn
    have bound (j) := abs_le.mp ((bounded hn lo j).trans (he j).le)
    exact ⟨⟨fun j => (bound j).1,fun j => (bound j).2⟩,hu⟩
  obtain ⟨u,hu,φ,hφ,h⟩ := compact.tendsto_subseq' inside.frequently
  have hl := lim.comp hφ.tendsto_atTop
  have root : Balanced L r u := by
    intro v hv
    have z : Tendsto (fun n => ∑ j, (R (φ n) j false * exp (fit L (R (φ n)) j) -
        R (φ n) j true) * v j) atTop
        (𝓝 (∑ j, (r j false * exp (u j) - r j true) * v j)) :=
      tendsto_finsetSum univ fun j _ => (((eval hl j false).mul
        ((Real.continuous_exp.tendsto (u j)).comp (tendsto_pi_nhds.mp h j))).sub (eval hl j true)).mul_const _
    apply tendsto_nhds_unique z
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [interior hl pos] with n hn
    exact (solution L hn).2.1 v hv
  obtain ⟨hx,hb,_⟩ := solution L pos
  rw [unique L pos hu.2 hx root hb] at h
  exact ⟨φ,h⟩

theorem measurableFit : Measurable (fit L) := by
  classical
  let s := {r : Mass G | Positive r}
  have op : IsOpen s := isOpen_iff_mem_nhds.mpr fun _ hr => interior tendsto_id hr
  have c : ContinuousOn (fit L) s := fun _ hr => (continuousFit L hr).continuousWithinAt
  have e : fit L = s.piecewise (fit L) 0 := by
    ext r j
    by_cases h : r ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
    · rw [Set.piecewise_eq_of_notMem _ _ _ h,fit,dite_eq_right (show ¬Positive r from h)]
      rfl
  rw [e]
  exact c.measurable_piecewise continuous_const.continuousOn op.measurableSet

noncomputable def logit (r : Mass G) : G → ℝ := fun j => log (r j true / r j false)

theorem correct {r : Mass G} (pos : Positive r) (model : logit r ∈ L) (j : G) :
    exp (fit L r j) = r j true / r j false := by
  have z : Balanced L r (logit r) := by
    intro v _
    apply sum_eq_zero
    intro i _
    rw [logit,exp_log (div_pos (pos i true) (pos i false)),
        mul_div_cancel₀ _ (pos i false).ne',sub_self,zero_mul]
  obtain ⟨hu,hb,_⟩ := solution L pos
  rw [unique L pos hu model hb z]
  exact exp_log (div_pos (pos j true) (pos j false))

end TopicsSampling.Entropy
