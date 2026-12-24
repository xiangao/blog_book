module
public import TopicsSampling.TreatmentLaw
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
open Real Finset Filter
open scoped Topology
namespace TopicsSampling.Entropy

variable {G : Type*} [Fintype G] (L : Submodule ℝ (G → ℝ))

/-- A log weight is in the linear span of the balance features.
    r j false and r j true are the two joint masses in stratum j. -/
abbrev Mass (G : Type*) := G → Bool → ℝ
def Positive (r : Mass G) := ∀ j d, 0 < r j d

noncomputable def loss (r : Mass G) (u : G → ℝ) :=
  ∑ j, (r j false * exp (u j) - r j true * u j)

def Balanced (r : Mass G) (u : G → ℝ) :=
  ∀ v ∈ L, ∑ j, (r j false * exp (u j) - r j true) * v j = 0

noncomputable def cost (a b : ℝ) := 2*a*|log (2*a/b)|
noncomputable def radius (r : Mass G) (i : G) :=
  (∑ j, (r j false + cost (r j true) (r j false))) / r i true

omit [Fintype G] in
theorem envelope (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*|x| ≤ b*exp x - a*x + cost a b := by
  unfold cost
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h]
    linarith [show 0 ≤ b*exp x by positivity,show 0 ≤ 2*a*|log (2*a/b)| by positivity]
  rw [abs_of_nonneg h]
  have q := mul_le_mul_of_nonneg_left (add_one_le_exp (x-log (2*a/b))) (show 0 ≤ 2*a by positivity)
  rw [exp_sub,exp_log (by positivity),show 2*a*(exp x/(2*a/b)) = b*exp x by field_simp] at q
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (log (2*a/b))) ha.le]

theorem bounded {r : Mass G} (pos : Positive r) {u : G → ℝ} (h : loss r u ≤ loss r 0)
    (i : G) : |u i| ≤ radius r i := by
  rw [radius,le_div_iff₀ (pos i true),mul_comm]
  have b := sum_le_sum (s := univ) fun j _ =>
    envelope _ _ (u j) (pos j true) (pos j false)
  apply (single_le_sum (f := fun j => r j true * |u j|)
    (fun j _ => mul_nonneg (pos j true).le (abs_nonneg _)) (mem_univ i)).trans
  apply b.trans
  simp only [loss,Pi.zero_apply,exp_zero,mul_one,mul_zero,sub_zero] at h
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add_left h _

theorem minimum {r : Mass G} (pos : Positive r) :
    ∃ u ∈ L, ∀ v ∈ L, loss r u ≤ loss r v := by
  let B := Set.Icc (-radius r) (radius r)
  have inside (v : G → ℝ) (hv : loss r v ≤ loss r 0) : v ∈ B :=
    ⟨fun i => (abs_le.mp (bounded pos hv i)).1,fun i => (abs_le.mp (bounded pos hv i)).2⟩
  have compact : IsCompact (B ∩ (L : Set (G → ℝ))) :=
    isCompact_Icc.inter_right L.isClosed_of_finiteDimensional
  have zero : (0 : G → ℝ) ∈ B ∩ (L : Set (G → ℝ)) := ⟨inside 0 le_rfl,L.zero_mem⟩
  have c : Continuous (loss r) := by unfold loss; fun_prop
  obtain ⟨u,hu,lo⟩ := compact.exists_isMinOn ⟨0,zero⟩ c.continuousOn
  refine ⟨u,hu.2,fun v hv => ?_⟩
  rcases le_total (loss r v) (loss r 0) with h|h
  · exact lo ⟨inside v h,hv⟩
  · exact (lo zero).trans h

theorem moment (r : Mass G) (u : G → ℝ) (hu : u ∈ L)
    (lo : ∀ v ∈ L, loss r u ≤ loss r v) : Balanced L r u := by
  intro v hv
  have d : HasDerivAt (fun t : ℝ => loss r (u + t • v))
      (∑ j, (r j false * exp (u j) - r j true) * v j) 0 := by
    unfold loss
    apply HasDerivAt.fun_sum
    intro j _
    have p := ((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (u j)
    simpa [sub_mul,mul_assoc] using
      ((p.exp.const_mul (r j false)).fun_sub (p.const_mul (r j true)))
  have m : IsLocalMin (fun t : ℝ => loss r (u + t • v)) 0 := by
    apply Eventually.of_forall
    intro t
    simp only [zero_smul,add_zero]
    exact lo _ (L.add_mem hu (L.smul_mem t hv))
  exact m.hasDerivAt_eq_zero d

theorem unique {r : Mass G} (pos : Positive r) {u v : G → ℝ} (hu : u ∈ L) (hv : v ∈ L)
    (a : Balanced L r u) (b : Balanced L r v) : u = v := by
  have k := congrArg₂ (· - ·) (a _ (L.sub_mem hu hv)) (b _ (L.sub_mem hu hv))
  rw [← sum_sub_distrib,sub_self] at k
  simp only [Pi.sub_apply,← sub_mul,sub_sub_sub_cancel_right,← mul_sub] at k
  by_contra h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have strict (j) (hj : u j ≠ v j) :
      0 < r j false * (exp (u j) - exp (v j)) * (u j - v j) := by
    rw [mul_assoc]
    apply mul_pos (pos j false)
    rcases lt_or_gt_of_ne hj with l|l
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_exp.mpr l)) (sub_neg.mpr l)
    · exact mul_pos (sub_pos.mpr (exp_lt_exp.mpr l)) (sub_pos.mpr l)
  have hk := sum_pos' (s := univ)
    (f := fun j => r j false * (exp (u j) - exp (v j)) * (u j - v j))
    (fun j _ => by by_cases hj : u j = v j; · simp [hj]
                   exact (strict j hj).le) ⟨i,mem_univ _,strict i hi⟩
  exact hk.ne' k

end TopicsSampling.Entropy
