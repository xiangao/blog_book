import TopicsLean.TwoWay
import TopicsLean.PartialFit

open Matrix Finset
namespace TopicsLean.FactorFit
open PartialFit Panel
variable {N K L : Type*} [Fintype N]

noncomputable def cols (X : Matrix N K ℝ) (P : L → (N → ℝ) →ₗ[ℝ] (N → ℝ)) :=
  Submodule.span ℝ ({1} ∪ Set.range (fun p : L × K => P p.1 (fun i => X i p.2)))

omit [Fintype N] in
theorem included (X : Matrix N K ℝ) (P : L → (N → ℝ) →ₗ[ℝ] (N → ℝ))
    (U : L → Submodule ℝ (N → ℝ)) (one : (1 : N → ℝ) ∈ ⨆ j, U j)
    (image : ∀ j v, P j v ∈ U j) : cols X P ≤ ⨆ j, U j := by
  apply Submodule.span_le.mpr
  rintro _ (h|⟨⟨j,k⟩,rfl⟩)
  · rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ one
  · exact Submodule.mem_iSup_of_mem j (image j _)

noncomputable def grand (X : Matrix N K ℝ) (k : K) : N → ℝ :=
  avg (fun i => X i k) • (1 : N → ℝ)

variable [Fintype L]

noncomputable def r (X : Matrix N K ℝ) (P : L → (N → ℝ) →ₗ[ℝ] (N → ℝ)) (k : K) :=
  (fun i => X i k) - grand X k - ∑ j, (P j (fun i => X i k) - grand X k)

theorem correction (X : Matrix N K ℝ) (P : L → (N → ℝ) →ₗ[ℝ] (N → ℝ)) (k : K) :
    (fun i => X i k - r X P k i) ∈ cols X P := by
  have hm : grand X k ∈ cols X P := (cols X P).smul_mem _
    (Submodule.subset_span (Or.inl rfl))
  change (fun i => X i k) - r X P k ∈ cols X P
  have h : (fun i => X i k) - r X P k =
      grand X k + ∑ j, (P j (fun i => X i k) - grand X k) := by unfold r; abel
  rw [h]
  apply (cols X P).add_mem hm
  exact (cols X P).sum_mem (fun j _ =>
    (cols X P).sub_mem (Submodule.subset_span (Or.inr ⟨(j,k),rfl⟩)) hm)

/-- The cross-averaging condition need only hold on the design columns. -/
theorem same [Fintype K] (X : Matrix N K ℝ) (P : L → (N → ℝ) →ₗ[ℝ] (N → ℝ))
    (U : L → Submodule ℝ (N → ℝ)) (one : (1 : N → ℝ) ∈ ⨆ j, U j)
    (image : ∀ j v, P j v ∈ U j)
    (orth : ∀ j v, P j v = 0 → ∀ z ∈ U j, v ⬝ᵥ z = 0)
    (const : ∀ j, P j 1 = 1) (own : ∀ j v, P j (P j v) = P j v)
    (cross : ∀ k j l, j ≠ l → P j (P l (fun i => X i k)) = grand X k)
    (y : N → ℝ) (b : K → ℝ) :
    hasSlope X (cols X P) y b ↔ hasSlope X (⨆ j, U j) y b := by
  have inc := included X P U one image
  let R : Matrix N K ℝ := fun i k => r X P k i
  have all : removes X R (⨆ j, U j) := by
    refine ⟨fun k => inc (correction X P k),?_⟩
    intro k z hz
    let H : Submodule ℝ (N → ℝ) := {
      carrier := {w | r X P k ⬝ᵥ w = 0}
      zero_mem' := dotProduct_zero _
      add_mem' := fun {a b} ha hb => (dotProduct_add _ a b).trans
        (by rw [show r X P k ⬝ᵥ a = 0 from ha,show r X P k ⬝ᵥ b = 0 from hb,add_zero])
      smul_mem' := fun c a ha => (dotProduct_smul c (r X P k) a).trans
        (by rw [show r X P k ⬝ᵥ a = 0 from ha,smul_zero]) }
    refine (Submodule.mem_iSup U).mp hz H ?_
    intro j w hw
    exact orth j _ (TwoWay.factors P (fun i => X i k) (grand X k)
      (fun l => by rw [grand,map_smul,const]) (fun l => own l _) (cross k) j) w hw
  have small : removes X R (cols X P) :=
    ⟨correction X P,fun k w hw => all.2 k w (inc hw)⟩
  rw [reduce _ _ _ small,reduce _ _ _ all]

/-- A coarser nested factor need not be orthogonal to the finer one.
    Its mean columns and all its dummies already lie in the finer space.
    A nonzero centered contrast shared by both certifies the failure. -/
theorem nested [Fintype K] (X R : Matrix N K ℝ)
    (fine coarse M B : Submodule ℝ (N → ℝ)) (sub : coarse ≤ fine)
    (small : B ≤ coarse) (inc : M ≤ fine) (h : removes X R M)
    (hf : removes X R fine) (v : N → ℝ) (hv : v ∈ coarse)
    (center : ∑ i, v i = 0) (positive : 0 < v ⬝ᵥ v) :
    (∃ w ∈ coarse, w ∈ fine ∧ (∑ i, w i) = 0 ∧ w ⬝ᵥ w ≠ 0) ∧
    ∀ y b, hasSlope X (M ⊔ B) y b ↔ hasSlope X (fine ⊔ coarse) y b := by
  refine ⟨⟨v,hv,sub hv,center,positive.ne'⟩,?_⟩
  intro y b
  have le : M ⊔ B ≤ fine := sup_le inc (small.trans sub)
  have e : removes X R (M ⊔ B) :=
    ⟨fun k => (show M ≤ M ⊔ B from le_sup_left) (h.1 k),fun k z hz => hf.2 k z (le hz)⟩
  rw [sup_eq_left.mpr sub,reduce _ _ _ e,reduce _ _ _ hf]

end TopicsLean.FactorFit
