module
public import TopicsSampling.TiltGradient

@[expose] public section
open MeasureTheory Filter Finset
namespace TopicsSampling.Exposure
noncomputable section

variable {Ω J : Type*} {G : MeasurableSpace Ω} [M : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype J]

/-- One observation is a whole cluster. The index can be position × arm.
    Use the joint exposure indicator divided by its conditional probability
    for W, and multiply by the observed outcome minus m to obtain R.
    Tilt.normalize gives the two conditional identities for this choice. -/
structure Cells (P : Measure Ω) (G : MeasurableSpace Ω) (W R m : J → Ω → ℝ) : Prop where
  sub : G ≤ M
  iw : ∀ j, Integrable (W j) P
  ir : ∀ j, Integrable (R j) P
  im : ∀ j, Integrable (m j) P
  base : ∀ j, StronglyMeasurable[G] (m j)
  pos : ∀ j, 0 ≤ᵐ[P] W j
  one : ∀ j, P[W j | G] =ᵐ[P] 1
  zero : ∀ j, P[R j | G] =ᵐ[P] 0

variable {W R m : J → Ω → ℝ}

def phi (P : Measure Ω) (R m : J → Ω → ℝ) (v : J → ℝ) (ω : Ω) :=
  ∑ j, v j * (R j ω + m j ω - ∫ x, m j x ∂P)

def path (P : Measure Ω) (G : MeasurableSpace Ω) (W R m : J → Ω → ℝ)
    (v : J → ℝ) (S : Ω → ℝ) (t : ℝ) :=
  ∑ j, v j * Tilt.path P G (W j) (R j) (m j) S t

theorem centered (c : Cells (M:=M) P G W R m) (v : J → ℝ) :
    Integrable (phi P R m v) P ∧ (∫ x, phi P R m v x ∂P) = 0 := by
  have i (j : J) : Integrable (fun x => v j*(R j x+m j x-∫ y, m j y ∂P)) P :=
    (((c.ir j).add (c.im j)).sub (integrable_const _)).const_mul _
  unfold phi
  refine ⟨integrable_finsetSum _ (fun j _ => i j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => i j)]
  exact sum_eq_zero fun j _ => by rw [integral_const_mul,
    Tilt.center (M:=M) (P:=P) (R:=R j) (m:=m j) c.sub (c.ir j) (c.im j) (c.zero j),mul_zero]

theorem gradient (c : Cells (M:=M) P G W R m) (v : J → ℝ) {S : Ω → ℝ} (h : Tilt.Score P S) :
    HasDerivAt (path P G W R m v S) (∫ x, phi P R m v x*S x ∂P) 0 := by
  have i (j : J) : Integrable (fun x => v j*((R j x+m j x-∫ y, m j y ∂P)*S x)) P :=
    (Tilt.product (M:=M) h (((c.ir j).add (c.im j)).sub (integrable_const _))).const_mul _
  simp_rw [phi,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun j _ => i j)]
  simp_rw [integral_const_mul]
  exact HasDerivAt.fun_sum fun j _ => (Tilt.gradient (M:=M) (P:=P) (R:=R j) (m:=m j) (W:=W j) (S:=S) c.sub (c.iw j) (c.ir j) (c.im j)
    (c.base j) (c.pos j) (c.one j) (c.zero j) h).const_mul (v j)

/-- The full observed cluster law permits all bounded mean-zero directions.
    A centered influence function representing those derivatives is unique. -/
theorem canonical (c : Cells (M:=M) P G W R m) (v : J → ℝ) {u : Ω → ℝ}
    (i : Integrable u P) (z : (∫ x, u x ∂P) = 0)
    (rep : ∀ S, Tilt.Score P S →
      HasDerivAt (path P G W R m v S) (∫ x, u x*S x ∂P) 0) :
    u =ᵐ[P] phi P R m v :=
  Tilt.unique (M:=M) (P:=P) i (centered (M:=M) c v).1 z (centered (M:=M) c v).2
    fun S h => (rep S h).unique (gradient (M:=M) c v h)

end
end TopicsSampling.Exposure
