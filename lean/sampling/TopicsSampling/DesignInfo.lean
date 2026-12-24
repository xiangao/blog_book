module
public import TopicsSampling.MultilevelNormal

@[expose] public section
open Matrix Finset Real
namespace TopicsSampling.Design
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
variable {A B : Matrix I I ℝ}

theorem spectral (h : A.PosDef) : log A.det ≤ A.trace - Fintype.card I := by
  have p := h.eigenvalues_pos
  rw [h.isHermitian.det_eq_prod_eigenvalues,h.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [log_prod (fun i _ => (p i).ne')]
  simpa [sum_sub_distrib] using
    (sum_le_sum (s:=univ) (fun i _ => log_le_sub_one_of_pos (p i)))

/-- Supporting plane of log det at A, via a square root of its inverse. -/
theorem tangent (a : A.PosDef) (b : B.PosDef) :
    log (B.det/A.det) ≤ (A⁻¹*B).trace - Fintype.card I := by
  obtain ⟨L,d,f⟩ := Multilevel.factor a.inv
  have h := b.mul_mul_conjTranspose_same (B:=L)
    (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr d)))
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have q := spectral h
  have e : (L*B*Lᵀ).det = B.det/A.det := by
    have t := congrArg Matrix.det f
    rw [det_mul,det_transpose,det_nonsing_inv,Ring.inverse_eq_inv] at t
    rw [det_mul,det_mul,det_transpose,div_eq_mul_inv,← t]
    ring
  rwa [e,trace_mul_cycle,f] at q

def info (x : J → I → ℝ) (w : J → ℝ) := ∑ j, w j • vecMulVec (x j) (x j)
def leverage (A : Matrix I I ℝ) (x : I → ℝ) := x ⬝ᵥ (A⁻¹ *ᵥ x)

theorem costs (A : Matrix I I ℝ) (x : J → I → ℝ) (w : J → ℝ) :
    (A⁻¹ * info x w).trace = ∑ j, w j * leverage A (x j) := by
  unfold info leverage
  rw [Matrix.mul_sum,trace_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_smul,mul_vecMulVec,trace_smul,trace_vecMulVec,dotProduct_comm]
  rfl

theorem mean (x : J → I → ℝ) (w : J → ℝ) (a : (info x w).PosDef) :
    ∑ j, w j * leverage (info x w) (x j) = (Fintype.card I:ℝ) := by
  rw [← costs,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr a.det_pos.ne'),trace_one]

theorem bound (a : A.PosDef) {x : J → I → ℝ} {w : J → ℝ} (b : (info x w).PosDef)
    (pos : ∀ j, 0 ≤ w j) (mass : ∑ j, w j = 1) {m : ℝ}
    (h : ∀ j, leverage A (x j) ≤ m) :
    log ((info x w).det/A.det) ≤ m - Fintype.card I := by
  have t := tangent a b
  rw [costs] at t
  have e := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (h j) (pos j))
  rw [← sum_mul,mass,one_mul] at e
  exact t.trans (sub_le_sub e le_rfl)

theorem optimal (a : A.PosDef) {x : J → I → ℝ} {w : J → ℝ} (b : (info x w).PosDef)
    (pos : ∀ j, 0 ≤ w j) (mass : ∑ j, w j = 1)
    (h : ∀ j, leverage A (x j) ≤ Fintype.card I) :
    (info x w).det ≤ A.det := by
  have e := bound a b pos mass h
  rw [sub_self,log_div b.det_pos.ne' a.det_pos.ne',sub_nonpos] at e
  exact (log_le_log_iff b.det_pos a.det_pos).mp e

/-- The Dea criterion bounds relative determinant efficiency. -/
theorem efficiency [Nonempty I] (a : A.PosDef) {x : J → I → ℝ} {w : J → ℝ}
    (b : (info x w).PosDef) (pos : ∀ j, 0 ≤ w j) (mass : ∑ j, w j = 1) {m : ℝ}
    (h : ∀ j, leverage A (x j) ≤ m) :
    let p := (Fintype.card I:ℝ)
    exp (1-1/(p/m)) ≤ (A.det/(info x w).det) ^ (1/p) := by
  intro p
  have hp : 0 < p := by unfold p; positivity
  have e := bound a b pos mass h
  rw [log_div b.det_pos.ne' a.det_pos.ne'] at e
  rw [rpow_def_of_pos (div_pos a.det_pos b.det_pos),exp_le_exp,
    log_div a.det_pos.ne' b.det_pos.ne']
  change _ ≤ m-p at e
  field_simp
  linarith

end
end TopicsSampling.Design
