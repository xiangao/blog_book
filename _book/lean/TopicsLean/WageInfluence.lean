import TopicsLean.WageGap

namespace TopicsLean.WageInfluence
open Finset

/-- Mix the fitted empirical distribution with mass s at a row.
    The nuisance predictions are kept fixed. -/
def path (m x s : ℝ) := m + s * (x-m)
noncomputable def ratio (m r x a : ℝ) := fun s => path m x s / path r a s

theorem slope (m r x a : ℝ) (hr : 0 < r) :
    HasDerivAt (ratio m r x a) ((x-a*(m/r))/r) 0 := by
  have h (u v : ℝ) : HasDerivAt (path u v) (v-u) 0 := by
    unfold path
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (v-u)).const_add u)
  have e := (h m x).div (h r a) (by simp [path,hr.ne'])
  unfold ratio
  convert e using 1
  simp only [path,zero_mul,add_zero]
  field_simp
  ring

/-- T and C are empirical treatment and weighted control residual sums
    divided by all rows. t and c are the corresponding contributions. -/
theorem corrected (T C r t c a : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s => ratio T r t a s - ratio C r c a s)
      ((t-c-a*((T-C)/r))/r) 0 := by
  convert (slope T r t a hr).sub (slope C r c a hr) using 1
  ring

theorem mixed (T C r t c a : ℝ) (hr : 0 < r) (hu : r < 1) :
    HasDerivAt (fun s => ratio T r t a s - ratio C (1-r) c (1-a) s)
      ((t-a*(T/r))/r - (c-(1-a)*(C/(1-r)))/(1-r)) 0 :=
  (slope T r t a hr).sub (slope C (1-r) c (1-a) (sub_pos.mpr hu))

theorem mismatch (T C r t c a : ℝ) :
    (t-a*(T/r-C/(1-r)))/r-c/(1-r) -
      ((t-a*(T/r))/r - (c-(1-a)*(C/(1-r)))/(1-r)) =
      C/(1-r)*(a/r-(1-a)/(1-r)) := by ring

theorem component (y b c a r m f : ℝ) :
    a*(y-m)/r - (a*(b-f)+c)/r = (a*(y-b)-c-a*(m-f))/r := by ring

/-- Incorrect centering in the first saved column leaves a nonzero mean. -/
theorem grand {I : Type*} [Fintype I] (a y q : I → ℝ) (r m g : ℝ)
    (hr : 0 < r) (mass : ∑ i, q i * a i = r)
    (mean : ∑ i, q i * a i * y i = r*m) :
    ∑ i, q i * (a i*(y i-g)/r) = m-g := by
  simp only [← mul_div_assoc,← mul_assoc,← sum_div,mul_sub,sum_sub_distrib,← sum_mul,
    mass,mean]
  field_simp
  ring

theorem inflation (r m g : ℝ) (lo : 0 < r) (hi : r < 1) (ne : m ≠ g) :
    0 < (m-g)^2 * (1-r)/r := by
  have := sub_ne_zero.mpr ne
  have := sub_pos.mpr hi
  positivity

/-- Variance of the grand-centered column after empirical centering
    minus variance of the actual treated-mean derivative. -/
theorem variance {I : Type*} [Fintype I] (a y q : I → ℝ) (r m g : ℝ)
    (hr : 0 < r) (one : ∑ i, q i = 1) (mass : ∑ i, q i * a i = r)
    (mean : ∑ i, q i * a i * y i = r*m) (bin : ∀ i, a i = 0 ∨ a i = 1) :
    (∑ i, q i * ((a i*(y i-g)/r - (m-g))^2 - (a i*(y i-m)/r)^2)) =
      (m-g)^2 * (1-r)/r := by
  have h (i : I) :
      q i * ((a i*(y i-g)/r - (m-g))^2 - (a i*(y i-m)/r)^2) =
      q i * (m-g)^2 + q i*a i*((g^2-m^2)/r^2 + 2*g*(m-g)/r) +
      q i*a i*y i*(2*(m-g)*(1-r)/r^2) := by
    rcases bin i with e|e
    · simp [e];left;ring
    · rw [e]; field_simp; ring
  simp only [h,sum_add_distrib,← sum_mul,one,mass,mean]
  field_simp
  ring

end TopicsLean.WageInfluence
