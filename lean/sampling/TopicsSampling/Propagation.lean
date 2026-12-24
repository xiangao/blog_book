module
public import TopicsSampling.Innovation

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace TopicsSampling.Kalman
noncomputable section
variable {Ω I J : Type*} [Fintype I] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → ℝ} {Y : J → Ω → ℝ}

/-- One state or observation equation, before conditioning on the new data. -/
def step (A : J → I → ℝ) (X : I → Ω → ℝ) (q : J → Ω → ℝ) (j : J) (w : Ω) :=
  lin (A j) X w + q j w

variable {q : J → Ω → ℝ} (A : J → I → ℝ) (hx : ∀ i, MemLp (X i) 2 P)
    (hq : ∀ j, MemLp (q j) 2 P) (orth : ∀ i j, cov[X i,q j;P] = 0)

include hx hq orth in
theorem cross (i : I) (j : J) :
    cov[X i,step A X q j;P] = ∑ a, A j a * cov[X i,X a;P] := by
  have h (a) := (hx a).const_mul (A j a)
  have m : MemLp (lin (A j) X) 2 P := memLp_finsetSum _ fun a _ => h a
  rw [show step A X q j = lin (A j) X + q j from rfl,covariance_add_right (hx i) m (hq j),orth,add_zero]
  unfold lin
  rw [covariance_fun_sum_right h (hx i)]
  simp only [covariance_const_mul_right]

include hx hq orth in
theorem propagate (j k : J) :
    cov[step A X q j,step A X q k;P] =
      (∑ a, ∑ b, A j a * cov[X a,X b;P] * A k b) + cov[q j,q k;P] := by
  have h (t a) := (hx a).const_mul (A t a)
  have m (t) : MemLp (lin (A t) X) 2 P := memLp_finsetSum _ fun a _ => h t a
  have st : MemLp (step A X q k) 2 P := (m k).add (hq k)
  have e : cov[q j,step A X q k;P] = cov[q j,q k;P] := by
    rw [show step A X q k = lin (A k) X + q k from rfl,covariance_add_right (hq j) (m k) (hq k),covariance_comm (X := q j) (Y := lin (A k) X)]
    unfold lin
    rw [covariance_fun_sum_left (h k) (hq j)]
    simp [covariance_const_mul_left,orth]
  rw [show step A X q j = lin (A j) X + q j from rfl,
    covariance_add_left (m j) (hq j) st,e]
  unfold lin
  rw [covariance_fun_sum_left (h j) st]
  simp only [covariance_const_mul_left,cross A hx hq orth,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end
end TopicsSampling.Kalman
