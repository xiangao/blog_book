import TopicsLean.Timing

open Finset Matrix
open scoped Matrix
namespace TopicsLean.TimingScores
open Timing BalancedFit PartialFit Panel EconometricsGuide.OLS

theorem orth {N : Type*} [Fintype N] (U : Submodule ℝ (N → ℝ))
    (y z : N → ℝ) (hz : z ∈ U) (best : ∀ w ∈ U, PartialFit.sq (y-z) ≤ PartialFit.sq (y-w))
    (v : N → ℝ) (hv : v ∈ U) : v ⬝ᵥ (y-z) = 0 := by
  let A : Matrix N Unit ℝ := fun i _ => v i
  have h : ∀ c, ssr A (y-z) 0 ≤ ssr A (y-z) c := by
    intro c
    have e : A *ᵥ c = c () • v := by
      ext i
      simp [A,mulVec,dotProduct,mul_comm]
    simp only [ssr,mulVec_zero,sub_zero,e,sub_sub]
    exact best _ (U.add_mem hz (U.smul_mem _ hv))
  have n := (minimizesSSR_iff_normal _ _ _).mp h
  rw [mulVec_zero,mulVec_zero] at n
  exact congrFun n.symm ()

variable {I T K : Type*} [Fintype I] [Nonempty I] [Fintype T] [Nonempty T]

/-- The difference between two nuisance fits is additive. If its
    total score on a centered date column vanishes, so does the
    score in every unit. -/
theorem each (v : I × T → ℝ) (hv : v ∈ additive I T) (p : T → ℝ)
    (h : (fun s : I × T => p s.2-avg p) ⬝ᵥ v = 0) (i : I) :
    ∑ t, (p t-avg p)*v (i,t) = 0 := by
  obtain ⟨a,b,e⟩ := hv
  have eq (j : I) : ∑ t, (p t-avg p)*v (j,t) = ∑ t, (p t-avg p)*b t := by
    simp only [e,mul_add,sum_add_distrib,Panel.orthogonal,zero_add]
  rw [eq]
  rw [dotProduct,Fintype.sum_prod_type] at h
  simp only [eq,sum_const,card_univ,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- The person contributions to the partial regression sandwich
    agree before finite-sample corrections. The outcome y here
    already has the common fitted interactions subtracted. -/
theorem same (d : I → ℝ) (p : K → T → ℝ)
    (U V : Submodule ℝ (I × T → ℝ)) (hu : controls d p U) (hv : controls d p V)
    (y a b : I × T → ℝ) (ha : a ∈ U) (hb : b ∈ V)
    (bestA : ∀ w ∈ U, PartialFit.sq (y-a) ≤ PartialFit.sq (y-w)) (bestB : ∀ w ∈ V, PartialFit.sq (y-b) ≤ PartialFit.sq (y-w))
    (i : I) (k : K) :
    ∑ t, R (interactions d p) (i,t) k * (y-a) (i,t) =
    ∑ t, R (interactions d p) (i,t) k * (y-b) (i,t) := by
  let q : I × T → ℝ := fun s => p k s.2 - avg (p k)
  have mem (W) (h : controls d p W) : q ∈ W := by
    convert W.sub_mem (h.2.2.1 k) (W.smul_mem (avg (p k)) h.1) using 1
    ext s
    simp [q]
  have zero : q ⬝ᵥ ((y-a)-(y-b)) = 0 := by
    rw [dotProduct_sub,orth U y a ha bestA q (mem _ hu),orth V y b hb bestB q (mem _ hv),sub_zero]
  have sub : (y-a)-(y-b) ∈ additive I T := by
    rw [show y-a-(y-b) = b-a by abel]
    exact (additive I T).sub_mem (hv.2.2.2 hb) (hu.2.2.2 ha)
  have e := each _ sub (p k) zero i
  rw [← sub_eq_zero,← sum_sub_distrib]
  simp only [Timing.residual,← mul_sub,mul_assoc,← mul_sum]
  exact mul_eq_zero_of_right _ e

end TopicsLean.TimingScores
