import TopicsLean.Panel
open Matrix
open scoped Matrix

namespace TopicsLean.PanelCoordinates
variable {I U : Type*}

def A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;-1,1]
def B : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;1,1]

theorem inverse :
    A.det = 1 ∧ B.det = 1 ∧ A*B = 1 ∧ B*A = 1 ∧ A⁻¹ = B := by
  have h : A*B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,B,mul_apply,Fin.sum_univ_two,one_apply]
  have k : B*A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,B,mul_apply,Fin.sum_univ_two,one_apply]
  exact ⟨by norm_num [A,det_fin_two],by norm_num [B,det_fin_two],h,k,inv_eq_right_inv h⟩

def raw (x m : I → ℝ) : Matrix I (Fin 2) ℝ := fun i => ![x i,m i]

theorem design (x m : I → ℝ) :
    raw (x-m) m = raw x m * A ∧ raw x m = raw (x-m) m * B := by
  constructor <;> ext i j <;> fin_cases j <;>
    simp [raw,A,B,mul_apply,Fin.sum_univ_two,sub_eq_add_neg]

theorem slopes (b c : ℝ) : A *ᵥ ![b,c] = ![b,c-b] ∧ B *ᵥ ![b,c-b] = ![b,c] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [A,B,mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem span (X : Matrix I (Fin 2) ℝ) :
    Set.range (fun b => (X*A) *ᵥ b) = Set.range (fun p => X *ᵥ p) := by
  ext y
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨A *ᵥ b,mulVec_mulVec ..⟩
  · rintro ⟨p,rfl⟩
    exact ⟨B *ᵥ p,by dsimp; rw [mulVec_mulVec,Matrix.mul_assoc,inverse.2.2.1,Matrix.mul_one]⟩

/-- Q can integrate a nonlinear likelihood with random effects.
    The nuisance design and mixing distribution must be held fixed
    at each u. Equality of optimal sets does not require uniqueness. -/
theorem parameters (X : Matrix I (Fin 2) ℝ) (Q : U → (I → ℝ) → ℝ)
    (b : Fin 2 → ℝ) (v : U) :
    (∀ u d, Q u ((X*A) *ᵥ d) ≤ Q v ((X*A) *ᵥ b)) ↔
    (∀ u p, Q u (X *ᵥ p) ≤ Q v (X *ᵥ (A *ᵥ b))) := by
  rw [mulVec_mulVec]
  constructor
  · intro h u p
    simpa only [mulVec_mulVec,Matrix.mul_assoc,inverse.2.2.1,Matrix.mul_one] using h u (B *ᵥ p)
  · intro h u d
    simpa only [mulVec_mulVec] using h u (A *ᵥ d)

theorem determinant [Fintype I] (X : Matrix I (Fin 2) ℝ) (W : Matrix I I ℝ) :
    ((X*A)ᵀ * W * (X*A)).det = (Xᵀ * W * X).det := by
  have eq : (X*A)ᵀ * W * (X*A) = Aᵀ * (Xᵀ * W * X) * A := by
    simp only [transpose_mul,Matrix.mul_assoc]
  rw [eq,det_mul,det_mul,det_transpose,inverse.1,one_mul,mul_one]

theorem covariance (u v w : ℝ) :
    A * !![u,v;v,w] * Aᵀ = !![u,v-u;v-u,u+w-2*v] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A,mul_apply,Fin.sum_univ_two] <;> ring

theorem reverse (V : Matrix (Fin 2) (Fin 2) ℝ) : B * (A*V*Aᵀ) * Bᵀ = V := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,inverse.2.2.2.1,one_mul,
    Matrix.mul_assoc,← transpose_mul,inverse.2.2.2.1,transpose_one,mul_one]

/-- Coefficient influence maps carry any common error covariance,
    including a block matrix of cluster residual outer products. -/
theorem sandwich [Fintype I] (L : Matrix (Fin 2) I ℝ) (S : Matrix I I ℝ) :
    (A*L)*S*(A*L)ᵀ = A*(L*S*Lᵀ)*Aᵀ := by
  simp only [transpose_mul,Matrix.mul_assoc]

theorem determinants (u v w : ℝ) : (A * !![u,v;v,w] * Aᵀ).det = u*w-v^2 := by
  rw [covariance]
  simp [det_fin_two]
  ring

/-- Full rank GLS. The same map carries every cluster influence. -/
theorem influence [Fintype I] (X : Matrix I (Fin 2) ℝ) (W : Matrix I I ℝ)
    (h : IsUnit (Xᵀ * W * X).det) :
    (Xᵀ * W * X)⁻¹ * (Xᵀ * W) =
      A * (((X*A)ᵀ * W * (X*A))⁻¹ * ((X*A)ᵀ * W)) := by
  let G := Xᵀ * W * X
  have eq : (X*A)ᵀ * W * (X*A) = Aᵀ * G * A := by
    simp only [G,transpose_mul,Matrix.mul_assoc]
  have inv : (Aᵀ * G * A)⁻¹ = B * G⁻¹ * Bᵀ := by
    apply inv_eq_right_inv
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Aᵀ * G) A,
      inverse.2.2.1,Matrix.mul_one,Matrix.mul_assoc Aᵀ G,Matrix.mul_nonsing_inv G h,
      Matrix.mul_one,← transpose_mul,inverse.2.2.2.1,transpose_one]
  rw [eq,inv,transpose_mul]
  simp only [← Matrix.mul_assoc,inverse.2.2.1,Matrix.one_mul]
  rw [Matrix.mul_assoc G⁻¹ Bᵀ Aᵀ,← transpose_mul,inverse.2.2.1,transpose_one,Matrix.mul_one]

end TopicsLean.PanelCoordinates
