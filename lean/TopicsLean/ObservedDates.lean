import TopicsLean.PartialFit
import TopicsLean.Panel

open Finset Matrix
namespace TopicsLean.ObservedDates
open PartialFit Panel
variable {I D K : Type*} {T : I → Type*}

def constant (T : I → Type*) : Submodule ℝ (Sigma T → ℝ) where
  carrier := {z | ∃ a : I → ℝ, ∀ p : Sigma T, z p = a p.1}
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,h⟩ ⟨b,k⟩
    exact ⟨a+b,fun p => by simp only [Pi.add_apply,h,k]⟩
  smul_mem' := by
    rintro r _ ⟨a,h⟩
    exact ⟨r • a,fun p => by simp only [Pi.smul_apply,h]⟩

variable [∀ i, Fintype (T i)]
noncomputable def mean (X : Matrix (Sigma T) K ℝ) (k : K) (p : Sigma T) :=
  avg fun t => X ⟨p.1,t⟩ k

noncomputable def residual (X : Matrix (Sigma T) K ℝ) : Matrix (Sigma T) K ℝ :=
  fun p k => X p k - mean X k p

noncomputable def means (X : Matrix (Sigma T) K ℝ) : Submodule ℝ (Sigma T → ℝ) :=
  Submodule.span ℝ ({1} ∪ Set.range (mean X))

theorem included (X : Matrix (Sigma T) K ℝ) : means X ≤ constant T := by
  apply Submodule.span_le.mpr
  rintro _ (h|⟨k,rfl⟩)
  · rw [Set.mem_singleton_iff] at h
    subst h
    exact ⟨1,fun _ => rfl⟩
  · exact ⟨fun i => avg fun t => X ⟨i,t⟩ k,fun _ => rfl⟩

section
variable [Fintype I] [∀ i, Nonempty (T i)]

theorem remove (X : Matrix (Sigma T) K ℝ) (U : Submodule ℝ (Sigma T → ℝ))
    (lo : means X ≤ U) (hi : U ≤ constant T) : removes X (residual X) U := by
  constructor
  · intro k
    have e : (fun p => X p k - residual X p k) = mean X k := by
      funext p
      exact sub_sub_cancel _ _
    rw [e]
    exact lo (Submodule.subset_span (Or.inr ⟨k,rfl⟩))
  · intro k z hz
    obtain ⟨a,h⟩ := hi hz
    rw [Fintype.sum_sigma]
    simp_rw [h]
    exact sum_eq_zero fun i _ => Panel.orthogonal (fun t => X ⟨i,t⟩ k) (a i)

/-- Stack all time-varying columns in X, including indicators for
    every factor except the one absorbed. Other invariant predictors
    may be added to the span of the column means. -/
theorem augmented [Fintype K] (X : Matrix (Sigma T) K ℝ)
    (U : Submodule ℝ (Sigma T → ℝ)) (lo : means X ≤ U) (hi : U ≤ constant T)
    (y : Sigma T → ℝ) (b : K → ℝ) :
    hasSlope X U y b ↔ hasSlope X (constant T) y b := by
  rw [reduce X _ U (remove X U lo hi),reduce X _ _ (remove X _ (included X) le_rfl)]

end

variable [DecidableEq D]

noncomputable def freq (s : Finset D) (d : D) :=
  avg (fun t : s => if (t:D) = d then (1:ℝ) else 0)

theorem indicator (s : Finset D) (d : D) :
    freq s d = (if d ∈ s then 1 else 0) / (s.card : ℝ) := by
  unfold freq avg
  rw [Fintype.card_coe]
  by_cases h : d ∈ s
  · let t : s := ⟨d,h⟩
    have e (r : s) : (r:D) = d ↔ r = t := by
      change (r:D) = (t:D) ↔ _
      exact Subtype.ext_iff.symm
    simp [e,h]
  · have e (r : s) : (r:D) ≠ d := fun k => h (k ▸ r.property)
    simp [e,h]

theorem support (s : Finset D) (d : D) :
    0 < freq s d ↔ d ∈ s := by
  rw [indicator]
  split
  · rename_i h
    have hp := card_pos.mpr (show s.Nonempty from ⟨d,h⟩)
    exact iff_of_true (by positivity) h
  · simp_all

/-- With at most one row per person-date, all date-indicator means
    are constant across persons exactly for common date support. -/
theorem redundant (s : I → Finset D) :
    (∀ d i j, freq (s i) d = freq (s j) d) ↔ ∀ i j, s i = s j := by
  constructor
  · intro h i j
    ext d
    rw [← support,← support,h d i j]
  · intro h d i j
    rw [h i j]

end TopicsLean.ObservedDates
