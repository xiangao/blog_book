module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Real
namespace TopicsSampling.Ordinal
noncomputable section

def normal := gaussianReal 0 1
instance normalProb : IsProbabilityMeasure normal := by unfold normal; infer_instance

def Φ (x : ℝ) : ℝ := normal.real (Iic x)

theorem strict : StrictMono Φ := by
  intro x y h
  have e : Iic y \ Iic x = Ioc x y := by ext t; simp [and_comm]
  have a : normal (Ioc x y) ≠ 0 := by
    intro z
    have q := gaussianReal_absolutelyContinuous' 0 (one_ne_zero) z
    rw [Real.volume_Ioc] at q
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' q
  have b : 0 < normal.real (Ioc x y) :=
    ENNReal.toReal_pos a (measure_ne_top _ _)
  rw [← e,measureReal_sdiff (Iic_subset_Iic.mpr h.le) measurableSet_Iic] at b
  exact sub_pos.mp b

theorem range (x : ℝ) : 0 < Φ x ∧ Φ x < 1 := by
  have l := strict (show x-1 < x by linarith)
  have r := strict (show x < x+1 by linarith)
  exact ⟨lt_of_le_of_lt measureReal_nonneg l,lt_of_lt_of_le r measureReal_le_one⟩

variable {K : ℕ}

def rating (θ : Fin K → ℝ) (y : ℝ) : ℕ := 1+(Finset.univ.filter fun i => θ i < y).card

/-- Right-closed intervals as in cut(). A value exactly at the kth
    threshold belongs to category k+1 for a zero-based index k. -/
theorem threshold {θ : Fin K → ℝ} (ord : StrictMono θ) (k : Fin K) (y : ℝ) :
    rating θ y ≤ 1 + k.val ↔ y ≤ θ k := by
  unfold rating
  rw [Nat.add_le_add_iff_left]
  constructor
  · intro h
    by_contra! a
    have s : Finset.Iic k ⊆ Finset.univ.filter (fun i => θ i < y) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ord.monotone
        (Finset.mem_Iic.mp hi)).trans_lt a⟩
    have j := (Finset.card_le_card s).trans h
    rw [Fin.card_Iic] at j
    omega
  · intro h
    rw [← Fin.card_Iio k]
    apply Finset.card_le_card
    exact fun _ hi => Finset.mem_Iio.mpr (ord.lt_iff_lt.mp
      ((Finset.mem_filter.mp hi).2.trans_le h))

theorem probit {θ : Fin K → ℝ} (ord : StrictMono θ) (k : Fin K) {σ : ℝ}
    (s : 0 < σ) (μ : ℝ) :
    normal.real {z | rating θ (μ+σ*z) ≤ 1+k.val} = Φ ((1/σ)*(θ k-μ)) := by
  unfold Φ
  congr 1
  ext x
  simp only [mem_ofPred_eq,threshold ord,mem_Iic,one_div,le_inv_mul_iff₀ s]
  constructor <;> intro h <;> linarith

theorem bin {θ : Fin K → ℝ} (ord : StrictMono θ) (j k : Fin K) (h : j < k)
    {σ : ℝ} (s : 0 < σ) (μ : ℝ) :
    normal.real {z | 1+j.val < rating θ (μ+σ*z) ∧ rating θ (μ+σ*z) ≤ 1+k.val} =
      Φ ((θ k-μ)/σ)-Φ ((θ j-μ)/σ) := by
  have a := (div_lt_div_iff_of_pos_right s).mpr (sub_lt_sub_right (ord h) μ)
  unfold Φ
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr a.le) measurableSet_Iic]
  congr 1
  ext z
  simp only [mem_ofPred_eq,← not_le,threshold ord,Set.mem_sdiff,mem_Iic,le_div_iff₀ s]
  constructor <;> rintro ⟨v,w⟩ <;> constructor <;> linarith

/-- Cumulative probabilities identify the category law. Equality of
    the two indices at distinct cutpoints fixes relative scale. -/
theorem relative {a b u v m n r₁ r₂ s t p q : ℝ} (ab : a < b)
    (hs : 0 < s) (ht : 0 < t) (hp : 0 < p) (hq : 0 < q)
    (A : Φ ((a-m)/s) = Φ ((u-r₁)/p)) (B : Φ ((b-m)/s) = Φ ((v-r₁)/p))
    (C : Φ ((a-n)/t) = Φ ((u-r₂)/q))
    (D : Φ ((b-n)/t) = Φ ((v-r₂)/q)) :
    t/s = q/p := by
  have l : (b-a)/s = (v-u)/p := by
    rw [show b-a = (b-m)-(a-m) by ring,sub_div,strict.injective A,strict.injective B,← sub_div]
    ring
  have r : (b-a)/t = (v-u)/q := by
    rw [show b-a = (b-n)-(a-n) by ring,sub_div,strict.injective C,strict.injective D,
      ← sub_div]
    ring
  field_simp at l r ⊢
  exact mul_left_cancel₀ (sub_pos.mpr ab).ne' (by linear_combination t*l-s*r)

end
end TopicsSampling.Ordinal
