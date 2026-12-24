module
public import TopicsSampling.EntropyScore

@[expose] public section
open Finset Filter
open scoped Topology
namespace TopicsSampling.Entropy

variable {I G : Type*} [Fintype G] [Nonempty G] [Fintype I]

noncomputable def mix (w : I → ℝ) (H : I → Mass G) : Mass G :=
  fun j d => ∑ i, w i * H i j d

omit [Nonempty G] in
theorem linear (w : I → ℝ) (r m : Mass G) (H K : I → Mass G) :
    derivative r m (mix w H) (mix w K) =
      ∑ i, w i * derivative r m (H i) (K i) := by
  simp only [derivative,mix,mul_sum,← mul_div_assoc,← sum_div,← sum_sub_distrib]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [Nonempty G] [Fintype G] in
theorem along (p s : I → ℝ) (H : I → Mass G) (t : ℝ) :
    mix (fun i => p i * (1+t*s i)) H =
      fun j d => mix p H j d + t*mix (fun i => p i*s i) H j d := by
  funext j d
  unfold mix
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- On finite support every centered score generates an admissible
    two-sided path through the observed law. -/
theorem admissible (p s : I → ℝ) (pos : ∀ i, 0 < p i)
    (mass : ∑ i, p i = 1) (zero : ∑ i, p i*s i = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, (∀ i, 0 < p i*(1+t*s i)) ∧ ∑ i, p i*(1+t*s i) = 1 := by
  have e : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < p i*(1+t*s i) := by
    apply Filter.eventually_all.mpr
    intro i
    have h : Continuous (fun t : ℝ => p i*(1+t*s i)) := by fun_prop
    exact (h.tendsto 0).eventually_const_lt (by simpa using pos i)
  filter_upwards [e] with t ht
  refine ⟨ht,?_⟩
  simp only [mul_add,mul_one,sum_add_distrib,mass,mul_left_comm (p _) t,← mul_sum,zero,mul_zero,add_zero]

/-- H is the vector of arm and stratum indicators, K the corresponding
    outcome totals. The derivative is the inner product of the score
    with the same influence function used for the sampling limit. -/
theorem gradient (p s : I → ℝ) (r m : Mass G) (H K : I → Mass G) (pos : Positive r)
    (h : mix p H = r) (k : mix p K = fun j d => r j d*m j d) :
    HasDerivAt (fun t : ℝ => functional (mix (fun i => p i*(1+t*s i)) H)
        (mix (fun i => p i*(1+t*s i)) K))
      (∑ i, p i*s i * derivative r m (H i) (K i)) 0 := by
  simp_rw [along,h,k]
  rw [← linear]
  exact path pos m _ _

theorem meanZero (p : I → ℝ) (r m : Mass G) (H K : I → Mass G) (pos : Positive r)
    (h : mix p H = r) (k : mix p K = fun j d => r j d*m j d) :
    ∑ i, p i*derivative r m (H i) (K i) = 0 := by
  rw [← linear,h,k,derivative]
  have z := (sharePos pos).ne'
  have e (j) : r j true*m j true - (m j false+target r m)*r j true -
      r j true/r j false*(r j false*m j false-m j false*r j false) =
      r j true*(m j true-m j false) - target r m*r j true := by ring
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,← share,target,div_mul_cancel₀ _ z,sub_self,zero_div]

/-- Any centered regular influence function must reproduce the
    path derivatives. Test the difference itself as a score. -/
theorem bound (p : I → ℝ) (r m : Mass G) (H K : I → Mass G) (pos : Positive r)
    (h : mix p H = r) (k : mix p K = fun j d => r j d*m j d)
    (hp : ∀ i, 0 < p i) (one : ∑ i, p i = 1) (v : I → ℝ) (z : ∑ i, p i*v i = 0)
    (reg : ∀ s : I → ℝ, (∑ i, p i*s i = 0) →
      (∀ᶠ t : ℝ in 𝓝 0, (∀ i, 0 < p i*(1+t*s i)) ∧ ∑ i, p i*(1+t*s i) = 1) →
      HasDerivAt (fun t : ℝ => functional (mix (fun i => p i*(1+t*s i)) H)
        (mix (fun i => p i*(1+t*s i)) K)) (∑ i, p i*s i*v i) 0) :
    let u := fun i => derivative r m (H i) (K i)
    u = v ∧ ∑ i, p i*u i^2 ≤ ∑ i, p i*v i^2 := by
  intro u
  have d : ∑ i, p i*(u i-v i) = 0 := by
    simp only [u,mul_sub,sum_sub_distrib,meanZero p r m H K pos h k,z,sub_self]
  have e := (gradient p _ r m H K pos h k).unique
    (reg _ d (admissible p _ hp one d))
  have eq : u = v := by
    by_contra bad
    obtain ⟨i,hi⟩ := Function.ne_iff.mp bad
    have a : 0 < ∑ j, p j*(u j-v j)^2 := sum_pos'
      (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos (hp i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩
    simp only [sq,← mul_assoc,mul_sub (p _ * _),sum_sub_distrib] at a
    exact a.ne' (sub_eq_zero.mpr e)
  exact ⟨eq,by rw [eq]⟩

end TopicsSampling.Entropy
