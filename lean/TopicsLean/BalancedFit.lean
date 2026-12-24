import TopicsLean.PartialFit
import TopicsLean.TwoWay

namespace TopicsLean.BalancedFit
open Panel PartialFit Matrix Finset

variable {I T K : Type*}

/-- Arbitrary additive controls. The intercept can be in either block. -/
def additive (I T : Type*) : Submodule ℝ (I × T → ℝ) where
  carrier := {z | ∃ (a : I → ℝ) (b : T → ℝ), ∀ p : I × T, z p = a p.1 + b p.2}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,h⟩ ⟨c,d,k⟩
    exact ⟨a+c,b+d,by intro p; simp only [Pi.add_apply,h,k]; ring⟩
  smul_mem' := by
    rintro r _ ⟨a,b,h⟩
    exact ⟨r • a,r • b,by intro p; simp only [Pi.smul_apply,smul_eq_mul,h,mul_add]⟩

theorem unit (a : I → ℝ) : (fun p : I × T => a p.1) ∈ additive I T :=
  ⟨a,0,by simp⟩

theorem date (b : T → ℝ) : (fun p : I × T => b p.2) ∈ additive I T :=
  ⟨0,b,by simp⟩

variable [Fintype I] [Fintype T]

noncomputable def u (X : Matrix (I × T) K ℝ) (k : K) (i : I) := avg fun t => X (i,t) k
noncomputable def v (X : Matrix (I × T) K ℝ) (k : K) (t : T) := avg fun i => X (i,t) k
noncomputable def R (X : Matrix (I × T) K ℝ) : Matrix (I × T) K ℝ :=
  fun p k => X p k - u X k p.1 - v X k p.2 + avg (u X k)

noncomputable def means (X : Matrix (I × T) K ℝ) : Submodule ℝ (I × T → ℝ) :=
  Submodule.span ℝ ({1} ∪ Set.range (fun k p => u X k p.1) ∪ Set.range (fun k p => v X k p.2))

theorem included (X : Matrix (I × T) K ℝ) : means X ≤ additive I T := by
  apply Submodule.span_le.mpr
  rintro _ ((h|⟨k,rfl⟩)|⟨k,rfl⟩)
  · rw [Set.mem_singleton_iff] at h
    rw [h]
    exact unit (fun _ => 1)
  · exact unit _
  · exact date _

theorem correction (X : Matrix (I × T) K ℝ) (k : K) :
    (fun p => X p k - R X p k) ∈ means X := by
  have hc : (1 : I × T → ℝ) ∈ means X := Submodule.subset_span (Or.inl (Or.inl rfl))
  have hu : (fun p : I × T => u X k p.1) ∈ means X :=
    Submodule.subset_span (Or.inl (Or.inr ⟨k,rfl⟩))
  have hv : (fun p : I × T => v X k p.2) ∈ means X :=
    Submodule.subset_span (Or.inr ⟨k,rfl⟩)
  convert (means X).sub_mem ((means X).add_mem hu hv) ((means X).smul_mem (avg (u X k)) hc) using 1
  funext p
  simp only [R,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
  ring

variable [Nonempty I] [Nonempty T]

theorem partialled (X : Matrix (I × T) K ℝ) (U : Submodule ℝ (I × T → ℝ))
    (lo : means X ≤ U) (hi : U ≤ additive I T) : removes X (R X) U := by
  refine ⟨fun k => lo (correction X k),?_⟩
  intro k z hz
  obtain ⟨a,b,h⟩ := hi hz
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  exact (TwoWay.balanced (fun i t => X (i,t) k)).2.2 a b

variable [Fintype K]

/-- Equal sets of minimizing slopes, including rank deficiency, for
    every intermediate design between the means and all indicators. -/
theorem equivalent (X : Matrix (I × T) K ℝ) (U : Submodule ℝ (I × T → ℝ))
    (lo : means X ≤ U) (hi : U ≤ additive I T) (y : I × T → ℝ) (b : K → ℝ) :
    hasSlope X U y b ↔ hasSlope X (additive I T) y b := by
  rw [reduce X _ U (partialled X U lo hi),reduce X _ _ (partialled X _ (included X) le_rfl)]

theorem twoWay (X : Matrix (I × T) K ℝ) (y : I × T → ℝ) (b : K → ℝ) :
    hasSlope X (means X) y b ↔ hasSlope X (additive I T) y b :=
  equivalent X _ le_rfl (included X) y b

end TopicsLean.BalancedFit
