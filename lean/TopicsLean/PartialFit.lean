import TopicsLean.OLSBase

open Finset Matrix
open scoped Matrix
namespace TopicsLean.PartialFit
open EconometricsGuide.OLS

variable {N K : Type*} [Fintype N] [Fintype K]

def sq (v : N → ℝ) := v ⬝ᵥ v

def hasSlope (X : Matrix N K ℝ) (U : Submodule ℝ (N → ℝ)) (y : N → ℝ) (b : K → ℝ) :=
  ∃ z ∈ U, ∀ c w, w ∈ U → sq (y - X *ᵥ b - z) ≤ sq (y - X *ᵥ c - w)

/-- A best nuisance fit exists even if the original controls are redundant. -/
theorem nuisance (U : Submodule ℝ (N → ℝ)) (y : N → ℝ) :
    ∃ z ∈ U, ∀ w ∈ U, sq (y-z) ≤ sq (y-w) := by
  classical
  let B := Module.finBasis ℝ U
  let D : Matrix N (Fin (Module.finrank ℝ U)) ℝ := fun i j => (B j).val i
  have ev (c : Fin (Module.finrank ℝ U) → ℝ) :
      D *ᵥ c = (B.equivFun.symm c : U).val := by
    rw [B.equivFun_symm_apply]
    ext i
    simp [D,mulVec,dotProduct,Submodule.coe_sum,Finset.sum_apply,mul_comm]
  obtain ⟨c,h⟩ := exists_minimizer D y
  refine ⟨D *ᵥ c,by rw [ev]; exact (B.equivFun.symm c).property,?_⟩
  intro w hw
  have eq : D *ᵥ (B.equivFun ⟨w,hw⟩) = w := by rw [ev,B.equivFun.symm_apply_apply]
  rw [← eq]
  exact h _

def removes (X R : Matrix N K ℝ) (U : Submodule ℝ (N → ℝ)) :=
  (∀ k, (fun i => X i k - R i k) ∈ U) ∧
  (∀ k z, z ∈ U → ∑ i, R i k * z i = 0)

theorem combined (X R : Matrix N K ℝ) (U : Submodule ℝ (N → ℝ))
    (h : removes X R U) (b : K → ℝ) :
    X *ᵥ b - R *ᵥ b ∈ U ∧ ∀ z ∈ U, (R *ᵥ b) ⬝ᵥ z = 0 := by
  constructor
  · have eq : X *ᵥ b - R *ᵥ b = ∑ k, b k • (fun i => X i k - R i k) := by
      ext i
      simp [mulVec,dotProduct,Finset.sum_apply,mul_sub,sum_sub_distrib,mul_comm]
    rw [eq]
    exact Submodule.sum_mem U fun k _ => U.smul_mem _ (h.1 k)
  · intro z hz
    have zero : Rᵀ *ᵥ z = 0 := funext fun k => h.2 k z hz
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,zero,zero_dotProduct]

theorem split (y a z : N → ℝ) (h : a ⬝ᵥ z = 0) :
    sq (y-a-z) = sq (y-a) + sq (y-z) - sq y := by
  have h' : z ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans h
  simp only [sq,sub_dotProduct,dotProduct_sub,h,h']
  ring

/-- A common residual matrix suffices for equality of the sets of
    fitted slopes. There is no rank assumption on the controls. -/
theorem reduce (X R : Matrix N K ℝ) (U : Submodule ℝ (N → ℝ))
    (h : removes X R U) (y : N → ℝ) (b : K → ℝ) :
    hasSlope X U y b ↔ ∀ c, ssr R y b ≤ ssr R y c := by
  let a := fun c => X *ᵥ c - R *ᵥ c
  have ha (c) : a c ∈ U := (combined X R U h c).1
  have e (c w) (hw : w ∈ U) :
      sq (y-X *ᵥ c-w) = ssr R y c + sq (y-(a c+w)) - sq y := by
    rw [show y-X *ᵥ c-w = y-R *ᵥ c-(a c+w) by unfold a; abel]
    exact split y _ _ ((combined X R U h c).2 _ (U.add_mem (ha c) hw))
  constructor
  · rintro ⟨z,hz,minim⟩ c
    have hz' := U.sub_mem (U.add_mem (ha b) hz) (ha c)
    have lo := minim c _ hz'
    rw [e b z hz,e c _ hz',add_sub_cancel] at lo
    linarith
  · intro hb
    obtain ⟨z,hz,fit⟩ := nuisance U y
    have hz' := U.sub_mem hz (ha b)
    refine ⟨_,hz',fun c w hw => ?_⟩
    rw [e b _ hz',e c w hw,add_sub_cancel]
    exact sub_le_sub (add_le_add (hb c) (fit _ (U.add_mem (ha c) hw))) le_rfl

theorem normal (X R : Matrix N K ℝ) (U : Submodule ℝ (N → ℝ))
    (h : removes X R U) (y : N → ℝ) (b : K → ℝ) :
    hasSlope X U y b ↔ Rᵀ *ᵥ (R *ᵥ b) = Rᵀ *ᵥ y :=
  (reduce X R U h y b).trans (minimizesSSR_iff_normal R y b)

theorem identified (X R : Matrix N K ℝ) (U : Submodule ℝ (N → ℝ))
    (h : removes X R U) (y : N → ℝ) (rank : Function.Injective (fun c => R *ᵥ c)) :
    ∃! b, hasSlope X U y b := by
  obtain ⟨b,hb⟩ := exists_minimizer R y
  refine ⟨b,(reduce X R U h y b).mpr hb,fun c hc => ?_⟩
  exact rank (fitted_unique R y ((reduce X R U h y c).mp hc) hb)

end TopicsLean.PartialFit
