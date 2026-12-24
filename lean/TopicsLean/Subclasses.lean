import TopicsLean.Matching

namespace TopicsLean.Subclasses
open Finset

variable {G : Type*} [Fintype G]

/-- On retained cells, any nonnegative target mass m can be shared
    uniformly within each arm. Each arm may have its own overall scale. -/
noncomputable def unit (n m : G → ℝ) (scale : ℝ) (g : G) :=
  scale * m g / n g

theorem aggregate (n m y : G → ℝ) (s : ℝ) (positive : ∀ g, 0 < n g) :
    (∑ g, n g * unit n m s g) = s * ∑ g, m g ∧
    (∑ g, n g * unit n m s g * y g) = s * ∑ g, m g * y g := by
  have e (g) : n g * unit n m s g = s*m g := by
    rw [unit,mul_div_cancel₀ _ (positive g).ne']
  simp only [e,mul_sum,mul_assoc,and_self]

theorem standardize (t c m a b : G → ℝ) (x y : ℝ)
    (ht : ∀ g, 0 < t g) (hc : ∀ g, 0 < c g) (hx : 0 < x) (hy : 0 < y) :
    (∑ g, t g * unit t m x g * a g)/(∑ g, t g * unit t m x g) -
    (∑ g, c g * unit c m y g * b g)/(∑ g, c g * unit c m y g) =
      (∑ g, m g * (a g-b g))/(∑ g, m g) := by
  rw [(aggregate t m a x ht).1,(aggregate t m a x ht).2,
      (aggregate c m b y hc).1,(aggregate c m b y hc).2,
      mul_div_mul_left _ _ hx.ne',mul_div_mul_left _ _ hy.ne']
  simp only [mul_sub,sum_sub_distrib,sub_div]

theorem odds (t c : ℝ) (ht : 0 < t) (hc : 0 < c) :
    let p := t / (t+c)
    p / (1-p) = t/c := by
  intro p
  have e : 1-p = c/(t+c) := by unfold p;field_simp
  rw [e]
  exact div_div_div_cancel_right₀ (add_pos ht hc).ne' t c

theorem normalize (t c : G → ℝ) (hc : ∀ g, 0 < c g) (ht : 0 < ∑ g, t g) :
    let s := (∑ g, c g)/(∑ g, t g)
    (∑ g, c g * unit c t s g) = ∑ g, c g := by
  intro s
  rw [(aggregate c t c s hc).1,div_mul_cancel₀ _ ht.ne']

theorem effective (n m : G → ℝ) (s : ℝ) (hn : ∀ g, 0 < n g) (hs : 0 < s) :
    (∑ g, n g * unit n m s g)^2 / (∑ g, n g * (unit n m s g)^2) =
    (∑ g, m g)^2 / (∑ g, m g^2 / n g) := by
  have e (g) : n g * (unit n m s g)^2 = s^2*(m g^2/n g) := by
    unfold unit
    field_simp [(hn g).ne']
    ring
  rw [(aggregate n m n s hn).1,mul_pow]
  simp_rw [e]
  rw [← mul_sum,mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]

/-- Coarsening leaves a residual gap controlled by the within-bin
    gaps. Exact equality of a feature in every bin is the zero case. -/
theorem coarsening (m a b : G → ℝ) (ε : ℝ)
    (hm : ∀ g, 0 ≤ m g) (one : ∑ g, m g = 1) (h : ∀ g, |a g-b g| ≤ ε) :
    |∑ g, m g * (a g-b g)| ≤ ε := by
  calc
    _ ≤ ∑ g, |m g * (a g-b g)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, m g * ε := sum_le_sum fun g _ => by
      rw [abs_mul,abs_of_nonneg (hm g)]
      exact mul_le_mul_of_nonneg_left (h g) (hm g)
    _ = ε := by rw [← sum_mul,one,one_mul]

/-- One subclass has one treated and two controls. The other has
    two treated and one control. The very same units give three targets. -/
theorem targets :
    let t : Fin 2 → ℝ := ![1,2]
    let c : Fin 2 → ℝ := ![2,1]
    let y : Fin 2 → ℝ := ![0,3]
    let f := fun m : Fin 2 → ℝ => (∑ i, m i*y i)/(∑ i, m i)
    f t = 2 ∧ f c = 1 ∧ f (t+c) = 3/2 := by
  norm_num [Fin.sum_univ_succ]

end TopicsLean.Subclasses
