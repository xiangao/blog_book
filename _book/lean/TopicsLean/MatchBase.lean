import Mathlib
-- Book 2, CausalEconometricsLean/Matching.lean at 7d995aa, lines 3–45, 142–161 and 182–248.
namespace CausalEconometrics.Matching

/-- One match per treated unit. Collecting the row-wise contrasts by donor
makes a reused control's weight its multiplicity divided by the treated count. -/
theorem reuseContrast {T C : Type*} [Fintype T] [Fintype C] [DecidableEq C]
    (donor : T → C) (yt : T → ℝ) (yc : C → ℝ) :
    (∑ i, (yt i - yc (donor i))) / Fintype.card T =
    (∑ i, yt i) / Fintype.card T -
    (∑ j, (∑ i : T, if donor i = j then (1:ℝ) else 0) * yc j) / Fintype.card T := by
  have h : (∑ j, (∑ i : T, if donor i = j then (1:ℝ) else 0) * yc j) =
      ∑ i, yc (donor i) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  rw [h, Finset.sum_sub_distrib, sub_div]

/-- Relative to independent matched rows of equal variance, reuse adds
two variance contributions per unordered pair sharing a donor. -/
theorem donorPairVariance {C : Type*} [Fintype C] (k : C → ℕ) (n variance : ℝ)
    (count : ∑ j, (k j : ℝ) = n) (hn : 0 < n) :
    variance * (∑ j, ((k j : ℝ)/n)^2) =
      variance/n + 2*variance*(∑ j, ((k j).choose 2 : ℝ))/n^2 := by
  have pair (m : ℕ) : (m : ℝ)^2 = m + 2*(m.choose 2 : ℝ) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      simp only [Nat.choose_one_right]
      nlinarith
  simp_rw [div_pow, ← Finset.sum_div, pair, Finset.sum_add_distrib, ← Finset.mul_sum, count]
  field_simp
  ring

/-- Unequal donor weights reduce effective sample size below the number
of donors. The inequality is Cauchy–Schwarz applied to the weight vector. -/
theorem essBound {C : Type*} [Fintype C] (w : C → ℝ)
    (positive : 0 < ∑ i, (w i)^2) :
    (∑ i, w i)^2 / (∑ i, (w i)^2) ≤ Fintype.card C := by
  apply (div_le_iff₀ positive).2
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : C => (1:ℝ)) w
  simpa using h

/-- ATT full matching assigns each control in subclass s the ratio of
treated to control counts, up to a common positive normalization. For
arbitrary subclass means, the weighted contrast is the treated-share
average of the within-subclass contrasts. -/
theorem fullMatchContrast {S : Type*} [Fintype S]
    (nt nc tmean cmean : S → ℝ) (scale : ℝ)
    (controls : ∀ s, 0 < nc s) (positive : 0 < ∑ s, nt s) (hs : 0 < scale) :
    let w := fun s => scale * nt s / nc s
    (∑ s, nt s * tmean s)/(∑ s, nt s) -
      (∑ s, nc s * w s * cmean s)/(∑ s, nc s * w s) =
      (∑ s, nt s * (tmean s-cmean s))/(∑ s, nt s) := by
  intro w
  have cancel s : nc s * w s = scale * nt s := by
    dsimp [w]
    field_simp [(controls s).ne']
  simp_rw [cancel, mul_assoc, mul_sub]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
  field_simp [hs.ne', positive.ne']
  ring

/-- A feasible positive exponential tilt minimizes relative entropy over
all nonnegative weights satisfying the same balance constraints. -/
theorem entropyBalanceMinimum {I J : Type*} [Fintype I] [Fintype J]
    (base w v : I → ℝ) (x : I → J → ℝ) (b : J → ℝ)
    (hb : ∀ i, 0 < base i) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i)
    (tilt : ∀ i, Real.log (w i / base i) = ∑ j, b j * x i j)
    (mass : ∑ i, v i = ∑ i, w i)
    (balance : ∀ j, ∑ i, v i * x i j = ∑ i, w i * x i j) :
    ∑ i, w i * Real.log (w i / base i) ≤ ∑ i, v i * Real.log (v i / base i) := by
  have linear (u : I → ℝ) : (∑ i, u i * Real.log (w i / base i)) =
      ∑ j, b j * ∑ i, u i * x i j := by
    simp_rw [tilt, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have tangent (i) : v i * Real.log (w i / base i) + v i - w i ≤
      v i * Real.log (v i / base i) := by
    rcases (hv i).eq_or_lt with h | h
    · simp [← h, (hw i).le]
    have t := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hw i) h)) h.le
    rw [Real.log_div (hw i).ne' h.ne', mul_sub, mul_sub, show v i * (w i / v i) = w i by field_simp] at t
    rw [Real.log_div (hw i).ne' (hb i).ne', Real.log_div h.ne' (hb i).ne']
    nlinarith
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => tangent i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, mass, add_sub_cancel_right, linear] at h
  simpa only [linear w, balance] using h

/-- A common nonnegative set of normalized control weights can match the
treated feature vector only if every linear combination of its coordinates
lies within the corresponding donor bounds. -/
theorem balanceFeasibilityBound {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (x : I → J → ℝ) (target b : J → ℝ) (lo hi : ℝ)
    (positive : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (balance : ∀ j, ∑ i, w i * x i j = target j)
    (bounds : ∀ i, (∑ j, b j * x i j) ∈ Set.Icc lo hi) :
    (∑ j, b j * target j) ∈ Set.Icc lo hi := by
  have avg : (∑ i, w i * ∑ j, b j * x i j) = ∑ j, b j * target j := by
    simp_rw [← balance, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [← avg]
  constructor
  · calc lo = ∑ i, w i * lo := by rw [← Finset.sum_mul, mass, one_mul]
         _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bounds i).1 (positive i)
  · calc _ ≤ ∑ i, w i * hi := Finset.sum_le_sum fun i _ =>
           mul_le_mul_of_nonneg_left (bounds i).2 (positive i)
         _ = hi := by rw [← Finset.sum_mul, mass, one_mul]

private theorem affineMeanExpansion {I : Type*} [Fintype I] {J : Type*} [Fintype J] (a : ℝ) (b : J → ℝ) (w : I → ℝ) (f : I → J → ℝ) :
      (∑ i, w i * (a + ∑ j, b j * f i j)) =
        (∑ i, w i) * a + ∑ j, b j * ∑ i, w i * f i j := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Balance of feature means transfers to the untreated conditional mean
under an affine outcome model, even for disjoint treated and donor samples. -/
theorem balanceAffineOutcome {T C J : Type*} [Fintype T] [Fintype C] [Fintype J]
    (u : T → ℝ) (v : C → ℝ) (x : T → J → ℝ) (z : C → J → ℝ)
    (a : ℝ) (b : J → ℝ) (mass : ∑ i, u i = ∑ k, v k)
    (balance : ∀ j, ∑ i, u i * x i j = ∑ k, v k * z k j) :
    (∑ i, u i * (a + ∑ j, b j * x i j)) =
      ∑ k, v k * (a + ∑ j, b j * z k j) := by
  rw [affineMeanExpansion, affineMeanExpansion, mass]
  simp_rw [balance]

end CausalEconometrics.Matching
