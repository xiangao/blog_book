import TopicsLean.Control

namespace TopicsLean.Control
open Finset Real
noncomputable section

/- Use arbitrary controls (including indicators) through their
    coefficient vector h. F is the coefficient on the excluded instrument. -/
variable {J : Type*} [Fintype J]

def residual (d z : ℝ) (x h : J → ℝ) (f : ℝ) :=
  d - f*z - ∑ j, x j*h j

def index (d z : ℝ) (x h : J → ℝ) (f b r : ℝ) (c : J → ℝ) :=
  b*d + r*residual d z x h f + ∑ j, x j*c j

def direct (d z : ℝ) (x : J → ℝ) (u v : ℝ) (a : J → ℝ) :=
  u*d + v*z + ∑ j, x j*a j

theorem forward (d z : ℝ) (x h : J → ℝ) (f b r : ℝ) (c : J → ℝ) :
    index d z x h f b r c =
      direct d z x (b+r) (-r*f) (fun j => c j-r*h j) := by
  unfold index residual direct
  simp only [mul_sub,sum_sub_distrib,mul_left_comm (x _) r,← mul_sum]
  ring

theorem inverse (d z : ℝ) (x h : J → ℝ) (f u v : ℝ) (a : J → ℝ) (hf : f ≠ 0) :
    direct d z x u v a =
      index d z x h f (u+v/f) (-v/f) (fun j => a j+(-v/f)*h j) := by
  rw [forward,show u+v/f+-v/f = u by ring,
    show -(-v/f)*f = v by field_simp]
  simp

/-- All likelihood values are preserved, without assuming the
    existence of a finite optimizer or correctness of the model. -/
theorem models {I : Type*} (d z : I → ℝ) (x : I → J → ℝ) (h : J → ℝ)
    (f : ℝ) (hf : f ≠ 0) :
    Set.range (fun p : ℝ × ℝ × (J → ℝ) => fun i =>
      index (d i) (z i) (x i) h f p.1 p.2.1 p.2.2) =
    Set.range (fun p : ℝ × ℝ × (J → ℝ) => fun i =>
      direct (d i) (z i) (x i) p.1 p.2.1 p.2.2) := by
  ext g
  constructor
  · rintro ⟨⟨b,r,c⟩,rfl⟩
    exact ⟨(b+r,-r*f,fun j => c j-r*h j),funext fun i => (forward _ _ _ _ _ _ _ _).symm⟩
  rintro ⟨⟨u,v,a⟩,rfl⟩
  exact ⟨(u+v/f,-v/f,fun j => a j+(-v/f)*h j),
    funext fun i => (inverse _ _ _ _ _ _ _ _ hf).symm⟩

theorem frozenTest (v f s : ℝ) (hf : f ≠ 0) :
    |(-v/f)/(s/|f|)| = |v/s| := by
  rw [abs_div,abs_div,abs_div,abs_neg,abs_abs,abs_div]
  exact div_div_div_cancel_right₀ (abs_ne_zero.mpr hf) _ _

/-- Refit and frozen residual estimates use the same unrestricted
    Poisson fit. Here q is the original and f the resampled first stage. -/
theorem draw (u v f q : ℝ) (hf : f ≠ 0) (hq : q ≠ 0) :
    (u+v/f)- (u+v/q) = (-v/f)*(f-q)/q := by
  field_simp
  ring

theorem correctedVariance {I : Type*} [Fintype I] (w z p : I → ℝ) (r f : ℝ) :
    let a := fun i => w i + z i/f
    ∑ i, (a i+(r/f)*p i)^2 =
      (∑ i, a i^2) + 2*(r/f)*(∑ i, a i*p i) + (r/f)^2*(∑ i, p i^2) := by
  intro a
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem duplicateLS {I : Type*} [Fintype I] (y : I → ℝ) (m : ℕ) (b : ℝ)
    (center : ∑ i, (y i-b) = 0) (a : Fin m → ℝ) :
    ∑ k, ∑ i, (y i-a k)^2 =
      m*(∑ i, (y i-b)^2) + Fintype.card I * ∑ k, (b-a k)^2 := by
  have e (k) : ∑ i, (y i-a k)^2 =
      (∑ i, (y i-b)^2) + Fintype.card I * (b-a k)^2 := by
    have eq (i) : (y i-a k)^2 = (y i-b)^2+(y i-b)*(2*(b-a k))+(b-a k)^2 := by ring
    simp only [eq,sum_add_distrib,← sum_mul,center,zero_mul,add_zero,sum_const,
      card_univ,nsmul_eq_mul]
  simp only [e,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end TopicsLean.Control
