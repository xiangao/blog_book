import TopicsLean.BalancedFit
open Matrix Finset
open scoped Matrix
namespace TopicsLean.Timing
open PartialFit BalancedFit Panel

variable {I T K : Type*}

def interactions (d : I → ℝ) (p : K → T → ℝ) : Matrix (I × T) K ℝ :=
  fun s k => d s.1 * p k s.2

def controls (d : I → ℝ) (p : K → T → ℝ) (U : Submodule ℝ (I × T → ℝ)) :=
  (1 : I × T → ℝ) ∈ U ∧ (fun s : I × T => d s.1) ∈ U ∧
  (∀ k, (fun s : I × T => p k s.2) ∈ U) ∧ U ≤ additive I T

theorem pooled {A : Type*} (d : I → ℝ) (p : K → T → ℝ) (x : A → I → ℝ) :
    controls d p (Submodule.span ℝ
      ({1,(fun s : I × T => d s.1)} ∪ Set.range (fun k s => p k s.2) ∪
        Set.range (fun j s => x j s.1))) := by
  refine ⟨Submodule.subset_span (Or.inl (Or.inl (Or.inl rfl))),
    Submodule.subset_span (Or.inl (Or.inl (Or.inr rfl))),
    fun k => Submodule.subset_span (Or.inl (Or.inr ⟨k,rfl⟩)),Submodule.span_le.mpr ?_⟩
  rintro z (((h|h)|⟨k,rfl⟩)|⟨j,rfl⟩)
  · rw [h]
    exact unit (fun _ => 1)
  · rw [Set.mem_singleton_iff] at h
    rw [h]
    exact unit d
  · exact date (p k)
  · exact unit (x j)

theorem full (d : I → ℝ) (p : K → T → ℝ) : controls d p (additive I T) :=
  ⟨unit (fun _ => 1),unit d,fun k => date (p k),le_rfl⟩

variable [Fintype I] [Fintype T]

theorem contain (d : I → ℝ) (p : K → T → ℝ) (U : Submodule ℝ (I × T → ℝ))
    (h : controls d p U) : means (interactions d p) ≤ U := by
  apply Submodule.span_le.mpr
  rintro z ((hz|⟨k,rfl⟩)|⟨k,rfl⟩)
  · rw [Set.mem_singleton_iff] at hz
    exact hz.symm ▸ h.1
  · convert U.smul_mem (avg (p k)) h.2.1 using 1
    funext s
    exact (TwoWay.commonTiming d (p k) s.1 s.2).1.trans (mul_comm _ _)
  · convert U.smul_mem (avg d) (h.2.2.1 k) using 1
    funext s
    exact (TwoWay.commonTiming d (p k) s.1 s.2).2

theorem residual (d : I → ℝ) (p : K → T → ℝ) (i : I) (t : T) (k : K) :
    R (interactions d p) (i,t) k = (d i-avg d)*(p k t-avg (p k)) := by
  have e : u (interactions d p) k = fun j => d j * avg (p k) :=
    funext fun j => (TwoWay.commonTiming d (p k) j t).1
  rw [R,e]
  have e' : avg (fun j => d j * avg (p k)) = avg d * avg (p k) := by
    unfold avg
    rw [← sum_mul]
    ring
  rw [e']
  change d i * p k t - d i * avg (p k) - avg (fun j => d j * p k t) + _ = _
  rw [(TwoWay.commonTiming d (p k) i t).2]
  ring

theorem same [Nonempty I] [Nonempty T] [Fintype K] (d : I → ℝ) (p : K → T → ℝ)
    (U : Submodule ℝ (I × T → ℝ)) (h : controls d p U) (y : I × T → ℝ) (b : K → ℝ) :
    hasSlope (interactions d p) U y b ↔ hasSlope (interactions d p) (additive I T) y b :=
  equivalent _ _ (contain d p U h) h.2.2.2 y b

end TopicsLean.Timing
