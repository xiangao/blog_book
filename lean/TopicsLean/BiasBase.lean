-- Book 2, CausalEconometricsLean/Sensitivity.lean at 7d995aa, lines 1–207.
import Mathlib

namespace CausalEconometrics.Sensitivity

/-- Chapter 5, omitted-variable bias. After removing the observed controls,
d and z are treatment and confounder sums of squares and c their cross
product. Removing treatment leaves confounder sum of squares v, outcome
sum of squares y, and outcome-confounder cross product k. The two normal
equations relate the reduced and full treatment slopes and confounder slope. -/
theorem omittedVariableBias (d z c v y k reduced full gamma : ℝ)
    (hd : 0 < d) (hz : 0 < z) (hy : 0 < y) (hv : 0 < v)
    (residual : v = z - c^2/d) (treatment : d*(reduced-full) = c*gamma)
    (confounder : v*gamma = k) :
    let rD := c^2/(d*z)
    let rY := k^2/(v*y)
    (reduced-full)^2 = (y/d) * rD*rY/(1-rD) := by
  dsimp only
  have det : d*z-c^2 = d*v := by
    rw [residual]
    field_simp
    ring
  have den : 1-c^2/(d*z) = v/z := by
    field_simp [hd.ne',hz.ne']
    nlinarith [det]
  have slope : reduced-full = c*gamma/d := by
    apply (eq_div_iff hd.ne').2
    linarith
  rw [slope, ← confounder, den]
  field_simp [hd.ne',hz.ne',hy.ne',hv.ne']
  ring

/-- With unequal partial R-squared values, residualizing the outcome
and treatment changes both sums of squares in the slope variance. -/
theorem benchmarkVariance (y d z v c k df : ℝ) (hy : 0 < y) (hd : 0 < d)
    (hz : 0 < z) (hv : 0 < v) (hf : 1 < df) (rank : c^2 < d*z) :
    let rD := c^2/(d*z)
    let rY := k^2/(v*y)
    ((y-k^2/v)/(df-1))/(d-c^2/z) =
      ((y/df)/d) * ((1-rY)/(1-rD)) * (df/(df-1)) := by
  dsimp only
  have yd : y-k^2/v = y*(1-k^2/(v*y)) := by
    field_simp
    ring
  have dd : d-c^2/z = d*(1-c^2/(d*z)) := by
    field_simp
    ring
  rw [yd,dd]
  have pos : 0 < 1-c^2/(d*z) := sub_pos.mpr ((div_lt_one (mul_pos hd hz)).mpr rank)
  generalize 1-k^2/(v*y) = a
  generalize hb : 1-c^2/(d*z) = b at *
  field_simp [hd.ne',pos.ne', (show df ≠ 0 by linarith), (show df-1 ≠ 0 by linarith)]
  ring

/-- Equal partial R-squared r suffices for a normalized squared bias b
exactly above the positive quadratic root. For explaining the full OLS
coefficient under conventional standard errors, b = t² / residual df. -/
theorem equalStrengthThreshold (b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) (hu : r < 1) :
    b ≤ r^2/(1-r) ↔ (Real.sqrt (b^2+4*b)-b)/2 ≤ r := by
  rw [le_div_iff₀ (by linarith : 0 < 1-r)]
  have rad : 0 ≤ b^2+4*b := by positivity
  have root := Real.sq_sqrt rad
  have pos := Real.sqrt_nonneg (b^2+4*b)
  constructor
  · intro h
    by_contra! small
    have neg := mul_pos (show 0 < Real.sqrt (b^2+4*b)-(2*r+b) by linarith)
      (show 0 < Real.sqrt (b^2+4*b)+(2*r+b) by linarith)
    nlinarith
  · intro h
    have prod := mul_nonneg (show 0 ≤ 2*r+b-Real.sqrt (b^2+4*b) by linarith)
      (show 0 ≤ 2*r+b+Real.sqrt (b^2+4*b) by linarith)
    nlinarith

/-- The robustness value is the smallest common upper bound on the two
partial R-squares that permits the requested squared bias. -/
theorem robustnessCommonCap (b cap : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ cap) (hu : cap < 1) :
    (∃ d ∈ Set.Icc (0 : ℝ) cap, ∃ y ∈ Set.Icc (0 : ℝ) cap,
      b ≤ d*y/(1-d)) ↔ (Real.sqrt (b^2+4*b)-b)/2 ≤ cap := by
  rw [← equalStrengthThreshold b cap hb hc hu]
  constructor
  · rintro ⟨d,hd,y,hy,h⟩
    have pos : 0 < 1-cap := by linarith
    have den : 1-cap ≤ 1-d := by linarith [hd.2]
    have num : d*y ≤ cap^2 := by
      simpa [sq] using mul_le_mul hd.2 hy.2 hy.1 hc
    exact h.trans ((div_le_div_of_nonneg_left (mul_nonneg hd.1 hy.1) pos den).trans
      (div_le_div_of_nonneg_right num pos.le))
  · intro h
    exact ⟨cap,⟨hc,le_rfl⟩,cap,⟨hc,le_rfl⟩,by simpa [sq] using h⟩

/-- Fix the confounder's treatment partial R-squared. The normalized squared bias
can reach b precisely above this outcome partial R-squared threshold. -/
theorem unequalPartialRSquared (b rD rY : ℝ) (pos : 0 < rD) (lt : rD < 1) :
    b ≤ rD*rY/(1-rD) ↔ b*(1-rD)/rD ≤ rY := by
  rw [le_div_iff₀ (sub_pos.mpr lt), div_le_iff₀ pos, mul_comm rY rD]

/-- An admissible outcome strength exists exactly when the treatment strength
reaches b/(1+b), allowing a perfect residual outcome fit. -/
theorem feasiblePartialRSquared (b rD : ℝ) (hb : 0 < b) (lo : 0 ≤ rD) (lt : rD < 1) :
    (∃ rY ∈ Set.Icc (0 : ℝ) 1, b ≤ rD*rY/(1-rD)) ↔ b/(1+b) ≤ rD := by
  rw [div_le_iff₀ (by linarith : 0 < 1+b)]
  constructor
  · rintro ⟨rY,hr,h⟩
    have bound := (le_div_iff₀ (sub_pos.mpr lt)).mp h
    nlinarith [mul_le_mul_of_nonneg_left hr.2 lo]
  · intro h
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, (le_div_iff₀ (sub_pos.mpr lt)).mpr ?_⟩
    nlinarith

/-- Equal partial R-squared removes the same fraction of residual outcome
and treatment sums of squares. Only the lost residual degree of freedom
changes the conventional OLS variance estimate for the treatment slope. -/
theorem equalStrengthVariance (y d df r : ℝ) (hd : 0 < d) (hf : 1 < df) (hr : r < 1) :
    (y*(1-r)/(df-1))/(d*(1-r)) = ((y/df)/d)*(df/(df-1)) := by
  field_simp [hd.ne', (show df ≠ 0 by linarith), (show df-1 ≠ 0 by linarith),
    (show 1-r ≠ 0 by linarith)]
  ring

/-- For a positive estimate, the lower confidence endpoint first reaches
zero when bias plus the adjusted margin reaches the estimate. In units
of the outcome-to-treatment residual scale, signal and margin are
|t|/sqrt(df) and the critical t divided by sqrt(df-1). -/
theorem equalStrengthLowerEndpoint (signal margin r : ℝ)
    (above : margin ≤ signal) (hr : 0 ≤ r) (hu : r < 1) :
    let b := (signal-margin)^2
    signal - Real.sqrt (r^2/(1-r)) - margin ≤ 0 ↔
      (Real.sqrt (b^2+4*b)-b)/2 ≤ r := by
  dsimp only
  rw [← equalStrengthThreshold _ r (sq_nonneg _) hr hu]
  have nonneg : 0 ≤ r^2/(1-r) := div_nonneg (sq_nonneg _) (by linarith)
  have eq := Real.sq_sqrt nonneg
  have pos := Real.sqrt_nonneg (r^2/(1-r))
  constructor
  · intro h
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt (r^2/(1-r))-(signal-margin) by linarith)
      (show 0 ≤ Real.sqrt (r^2/(1-r))+(signal-margin) by linarith)]
  · intro h
    by_contra! hbad
    nlinarith [mul_pos (show 0 < signal-margin-Real.sqrt (r^2/(1-r)) by linarith)
      (show 0 < signal-margin+Real.sqrt (r^2/(1-r)) by linarith)]

/-- Holding treatment R-squared fixed, maximize the sum of adverse bias
and the adjusted confidence margin over outcome R-squared. The common
denominator sqrt(1-d) is independent of the optimization. -/
theorem confidenceWorstOutcomeStrength (d k : ℝ) (hd : 0 < d) (hk : 0 ≤ k) :
    let loss := fun y : ℝ => Real.sqrt d * Real.sqrt y + k * Real.sqrt (1-y)
    (∀ y ∈ Set.Icc (0 : ℝ) 1, loss y ≤ Real.sqrt (d+k^2)) ∧
      ∃ y ∈ Set.Icc (0 : ℝ) 1, y = d/(d+k^2) ∧ loss y = Real.sqrt (d+k^2) := by
  intro loss
  have pos : 0 < d+k^2 := by positivity
  constructor
  · intro y hy
    have sy := Real.sq_sqrt hy.1
    have sc := Real.sq_sqrt (sub_nonneg.mpr hy.2)
    have sd := Real.sq_sqrt hd.le
    have bound : (loss y)^2 ≤ d+k^2 := by
      calc
        _ ≤ (Real.sqrt d^2+k^2)*(Real.sqrt y^2+Real.sqrt (1-y)^2) := by
          dsimp [loss]
          nlinarith only [sq_nonneg (Real.sqrt d*Real.sqrt (1-y)-k*Real.sqrt y)]
        _ = _ := by rw [sd,sy,sc]; ring
    exact Real.le_sqrt_of_sq_le bound
  · refine ⟨d/(d+k^2),⟨div_nonneg hd.le pos.le,(div_le_one pos).2 (by nlinarith)⟩,rfl,?_⟩
    have rest : 1-d/(d+k^2) = k^2/(d+k^2) := by field_simp
    dsimp [loss]
    rw [rest,Real.sqrt_div hd.le,Real.sqrt_div (sq_nonneg k),Real.sqrt_sq hk]
    field_simp [(Real.sqrt_pos.mpr pos).ne']
    nlinarith [Real.sq_sqrt hd.le,Real.sq_sqrt pos.le]

/-- Minimum treatment-side strength for the adverse lower confidence limit
to reach zero when the outcome-side partial R-squared is unrestricted. -/
theorem confidenceTreatmentThreshold (s d k : ℝ) (hs : 0 ≤ s)
    (hd : 0 < d) (hu : d < 1) (hk : 0 ≤ k) :
    (∃ y ∈ Set.Icc (0 : ℝ) 1, s * Real.sqrt (1-d) ≤
      Real.sqrt d * Real.sqrt y + k * Real.sqrt (1-y)) ↔
      (s^2-k^2)/(1+s^2) ≤ d := by
  obtain ⟨upper,y,hy,_,attain⟩ := confidenceWorstOutcomeStrength d k hd hk
  have red : (∃ z ∈ Set.Icc (0 : ℝ) 1, s * Real.sqrt (1-d) ≤
      Real.sqrt d * Real.sqrt z + k * Real.sqrt (1-z)) ↔
      s * Real.sqrt (1-d) ≤ Real.sqrt (d+k^2) :=
    ⟨fun ⟨z,hz,h⟩ => h.trans (upper z hz),fun h => ⟨y,hy,h.trans_eq attain.symm⟩⟩
  rw [red,div_le_iff₀ (by positivity : 0 < 1+s^2)]
  have sqL := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have sqR := Real.sq_sqrt (by positivity : 0 ≤ d+k^2)
  have posL := mul_nonneg hs (Real.sqrt_nonneg (1-d))
  have posR := Real.sqrt_nonneg (d+k^2)
  rw [← sq_le_sq₀ posL posR,mul_pow,sqL,sqR]
  constructor <;> intro h <;> nlinarith

/-- Coordinates in an orthonormal residual basis: treatment, outcome after
treatment, and a direction orthogonal to both. The resulting unit vector
has exactly the specified two squared partial correlations. -/
theorem confounderCoordinates (d y : ℝ) (hd : d ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    let a := Real.sqrt d
    let b := Real.sqrt (1-d) * Real.sqrt y
    let c := Real.sqrt (1-d) * Real.sqrt (1-y)
    a^2+b^2+c^2 = 1 ∧ a^2 = d ∧ b^2/(b^2+c^2) = y := by
  intro a b c
  have ha : a^2 = d := Real.sq_sqrt hd.1
  have hb : b^2 = (1-d)*y := by simp [b,mul_pow,Real.sq_sqrt,hd.2.le,hy.1]
  have hc : c^2 = (1-d)*(1-y) := by simp [c,mul_pow,Real.sq_sqrt,hd.2.le,hy.2]
  rw [ha,hb,hc]
  refine ⟨by ring,rfl,?_⟩
  rw [show (1-d)*y+(1-d)*(1-y)=1-d by ring]
  field_simp [(sub_pos.mpr hd.2).ne']

end CausalEconometrics.Sensitivity
