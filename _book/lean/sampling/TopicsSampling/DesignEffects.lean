module
public import TopicsSampling.DesignFit

@[expose] public section
open Matrix Finset
namespace TopicsSampling.Design
noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

def risk (p : A → ℝ) (q : I → ℝ) (Y : A → I → ℝ) (f : A → ℝ) (g : I → ℝ) :=
  ∑ a, p a * ∑ i, q i*(Y a i - f a - g i)^2

/-- The index i combines the respondent and the other attributes.
    Unrestricted level effects include the intercept. At an additive
    optimum, a separate change in any one level cannot improve fit. -/
theorem residual {p f : A → ℝ} {q g : I → ℝ} {Y : A → I → ℝ}
    (mass : ∑ i, q i = 1) (best : ∀ u, risk p q Y f g ≤ risk p q Y u g)
    (a : A) (ha : 0 < p a) : ∑ i, q i*(Y a i - f a - g i) = 0 := by
  classical
  let z := ∑ i, q i*(Y a i - f a - g i)
  let u := fun b => f b + if b = a then z else 0
  have h := sub_nonneg.mpr (best u)
  unfold risk at h
  rw [← sum_sub_distrib,sum_eq_single a] at h
  · simp only [u,ite_true] at h
    rw [← mul_sub,← sum_sub_distrib] at h
    have e (i : I) :
        q i*(Y a i-(f a+z)-g i)^2 - q i*(Y a i-f a-g i)^2 =
          q i*z^2 - q i*(Y a i-f a-g i)*(2*z) := by ring
    simp_rw [e] at h
    rw [sum_sub_distrib,← sum_mul,← sum_mul,mass] at h
    change 0 ≤ p a*(1*z^2-z*(2*z)) at h
    exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith [nonneg_of_mul_nonneg_right h ha]) (sq_nonneg z))
  · intro b _ hb
    simp [u,hb]
  · simp

theorem amce {p f : A → ℝ} {q g : I → ℝ} {Y : A → I → ℝ}
    (mass : ∑ i, q i = 1) (best : ∀ u, risk p q Y f g ≤ risk p q Y u g)
    (a b : A) (ha : 0 < p a) (hb : 0 < p b) :
    f a - f b = ∑ i, q i*(Y a i - Y b i) := by
  have u := residual mass best a ha
  have v := residual mass best b hb
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul] at u v ⊢
  linarith

/-- Each unobserved mean can be chosen separately. Fixed cells have
    identical lower and upper limits. This gives attainable endpoints
    even when outcomes are discrete and both endpoints are feasible. -/
theorem sharp (p l h r s : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (u : ∀ i, l i ≤ h i) (v : ∀ i, r i ≤ s i) :
    let values := {t | ∃ y z : I → ℝ, (∀ i, l i ≤ y i ∧ y i ≤ h i) ∧
      (∀ i, r i ≤ z i ∧ z i ≤ s i) ∧ t = ∑ i, p i*(y i-z i)}
    IsLeast values (∑ i, p i*(l i-s i)) ∧ IsGreatest values (∑ i, p i*(h i-r i)) := by
  intro values
  refine ⟨⟨⟨l,s,fun i => ⟨le_rfl,u i⟩,fun i => ⟨v i,le_rfl⟩,rfl⟩,?_⟩,
    ⟨⟨h,r,fun i => ⟨u i,le_rfl⟩,fun i => ⟨le_rfl,v i⟩,rfl⟩,?_⟩⟩
  · rintro _ ⟨y,z,a,b,rfl⟩
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub (a i).1 (b i).2) (hp i)
  · rintro _ ⟨y,z,a,b,rfl⟩
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub (a i).2 (b i).1) (hp i)

end
end TopicsSampling.Design
