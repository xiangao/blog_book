module
public import TopicsSampling.ListNormal
public import TopicsSampling.Ratio

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Real TopicsSampling.Ordinal
open scoped Topology
namespace TopicsSampling.ListTest
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def upper (p : I → ℝ) (D : I → ℤ) (k : ℤ) :=
  ∑ i, if k ≤ D i then p i else 0

/-- Append an independent increment. In the example we append four
    neutral differences and one Bernoulli response per pair of people. -/
theorem append (p : I → ℝ) (q : J → ℝ) (D : I → ℤ) (E : J → ℤ) (k : ℤ) :
    upper (fun z : I × J => p z.1*q z.2) (fun z => D z.1+E z.2) k =
      ∑ j, q j * upper p D (k-E j) := by
  rw [upper,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [upper,mul_sum]
  apply sum_congr rfl
  intro i _
  simp [mul_ite,mul_comm]

theorem pair (p : ℝ) (f : ℤ → ℝ) (k : ℤ) :
    (1-p)*(1-p)*f k + p*p*f k + p*(1-p)*f (k-1) + (1-p)*p*f (k+1) =
      (1-2*p*(1-p))*f k+p*(1-p)*(f (k-1)+f (k+1)) := by ring

theorem step (p : I → ℝ) (D : I → ℤ) (k : ℤ) :
    upper p D (k-1) = upper p D k + ∑ i, if D i = k-1 then p i else 0 := by
  rw [upper,upper,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

theorem decreasing {p : I → ℝ} (D : I → ℤ) (pos : ∀ i, 0 ≤ p i)
    {j k : ℤ} (h : j ≤ k) : upper p D k ≤ upper p D j := by
  apply sum_le_sum
  intro i _
  split_ifs <;> first | exact le_rfl | exact pos i | omega

/-- Optimal among deterministic upper-tail cutoffs at this fixed size. -/
theorem critical {p q : I → ℝ} (D : I → ℤ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {α : ℝ} {k : ℤ} (ok : upper p D k ≤ α) (prev : α < upper p D (k-1)) (j : ℤ) :
    (upper p D j ≤ α ↔ k ≤ j) ∧
    (upper p D j ≤ α → upper q D j ≤ upper q D k) := by
  have a : upper p D j ≤ α → k ≤ j := by
    intro h
    by_contra! n
    exact prev.not_ge ((decreasing D hp (show j ≤ k-1 by omega)).trans h)
  exact ⟨⟨a,fun h => (decreasing D hp h).trans ok⟩,fun h => decreasing D hq (a h)⟩

theorem coin (u v α : ℝ) (lo : u ≤ α) (hi : α < u+v) :
    0 ≤ (α-u)/v ∧ (α-u)/v < 1 ∧ u+(α-u)/v*v = α := by
  have h : 0 < v := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr lo) h.le,(div_lt_one h).mpr (by linarith),
    by rw [div_mul_cancel₀ _ h.ne'];ring⟩

theorem disclosure (n s k : ℕ) (a : n ≤ k) (b : s ≤ 1) :
    (n+s = 0 → s = 0) ∧ (n+s = k+1 → s = 1) := by omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Fixed positive alternative, with a critical value tending to zero.
    The rejection indicator converges almost surely. -/
theorem fixed {X : ℕ → Ω → ℝ} (i : iIndepFun X P)
    (d : ∀ j, IdentDistrib (X j) (X 0) P P) (m : Integrable (X 0) P)
    (a : 0 < P[X 0]) {c : ℕ → ℝ} (lim : Tendsto c atTop (𝓝 0)) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop, c n < Ratio.avg X id n w := by
  filter_upwards [Ratio.average i d measurable_id m] with w h
  exact lim.eventually_lt h a

end
end TopicsSampling.ListTest
