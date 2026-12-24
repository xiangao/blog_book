import TopicsLean.Bias

namespace TopicsLean.RobustEndpoint
open CausalEconometrics.Sensitivity Real

/-- All quantities use the short outcome to treatment residual scale.
    k is the critical t divided by the square root of the long df. -/
noncomputable def loss (d y k : ℝ) := sqrt d * sqrt y + k * sqrt (1-y)
def reaches (s k d y : ℝ) := s * sqrt (1-d) ≤ loss d y k
def allowed (s k d y : ℝ) :=
  ∃ a ∈ Set.Icc (0:ℝ) d, ∃ b ∈ Set.Icc (0:ℝ) y, reaches s k a b

theorem monotone (s k d y a : ℝ) (hs : 0 ≤ s) (ha : a ≤ d)
    (h : reaches s k a y) : reaches s k d y := by
  apply le_trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub_left ha _)) hs)
  exact h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ha) (sqrt_nonneg _)) _)

theorem dot (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    sqrt a * sqrt b + sqrt (1-a) * sqrt (1-b) ≤ 1 := by
  nlinarith only [sq_nonneg (sqrt a-sqrt b),sq_nonneg (sqrt (1-a)-sqrt (1-b)),
    sq_sqrt ha.1,sq_sqrt hb.1,sq_sqrt (sub_nonneg.mpr ha.2),sq_sqrt (sub_nonneg.mpr hb.2)]

/-- For an outcome cap below the unconstrained maximizer, the worst
    endpoint uses both caps. -/
theorem increasing (d k y b : ℝ) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) y)
    (region : y*(d+k^2) ≤ d) : loss d b k ≤ loss d y k := by
  rcases hy.1.eq_or_lt with h|h
  · rw [le_antisymm hb.2 (h ▸ hb.1 : y ≤ b)]
  have z : k * sqrt y ≤ sqrt d * sqrt (1-y) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,
        sq_sqrt h.le,sq_sqrt hd,sq_sqrt (sub_nonneg.mpr hy.2)]
    nlinarith
  have a := dot y b hy ⟨hb.1,hb.2.trans hy.2⟩
  have q : sqrt (1-y)*(sqrt (1-b)-sqrt (1-y)) ≤ sqrt y*(sqrt y-sqrt b) := by
    nlinarith [sq_sqrt h.le,sq_sqrt (sub_nonneg.mpr hy.2)]
  have p := mul_le_mul_of_nonneg_right z
    (sub_nonneg.mpr (sqrt_le_sqrt (sub_le_sub_left hb.2 1)))
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr h)
  unfold loss
  nlinarith only [p,mul_le_mul_of_nonneg_left q (sqrt_nonneg d)]

theorem capped (s k d y : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (region : y*(d+k^2) ≤ d) :
    allowed s k d y ↔ reaches s k d y := by
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact (monotone s k d b a hs ha.2 h).trans (increasing d k y b hd hk hy hb region)
  · exact fun h => ⟨d,⟨hd,le_rfl⟩,y,⟨hy.1,le_rfl⟩,h⟩

/-- Above the critical cap, a smaller outcome R² can be more adverse
    because explaining more of Y also shortens the confidence interval. -/
theorem interior (s k d y : ℝ) (hs : 0 ≤ s) (hd : 0 < d) (hu : d < 1) (hk : 0 ≤ k)
    (hy : y ≤ 1) (region : d ≤ y*(d+k^2)) :
    allowed s k d y ↔ (s^2-k^2)/(1+s^2) ≤ d := by
  rw [← confidenceTreatmentThreshold s d k hs hd hu hk]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨b,⟨hb.1,hb.2.trans hy⟩,monotone s k d b a hs ha.2 h⟩
  · rintro ⟨b,hb,h⟩
    obtain ⟨upper,z,hz,ez,attain⟩ := confidenceWorstOutcomeStrength d k hd hk
    have le : z ≤ y := by rw [ez,div_le_iff₀ (by positivity)];exact region
    exact ⟨d,⟨hd.le,le_rfl⟩,z,⟨hz.1,le⟩,h.trans ((upper _ hb).trans_eq attain.symm)⟩

theorem common (s k r : ℝ) (hs : 0 ≤ s) (hk : 0 ≤ k) (hr : 0 ≤ r) (hu : r < 1)
    (region : r+k^2 ≤ 1) :
    let b := (max 0 (s-k))^2
    allowed s k r r ↔ (sqrt (b^2 + 4*b)-b)/2 ≤ r := by
  intro b
  rw [capped _ _ _ _ hs hr hk ⟨hr,hu.le⟩ (by nlinarith [mul_le_mul_of_nonneg_left region hr]),
    ← equalStrengthThreshold _ r (by unfold b;positivity) hr hu]
  have hp := sub_pos.mpr hu
  have e : sqrt r * sqrt r = r := mul_self_sqrt hr
  rw [reaches,loss,e,le_div_iff₀ hp]
  rcases le_total s k with h|h
  · rw [show b = 0 by simp [b,max_eq_left (sub_nonpos.mpr h)],zero_mul]
    exact iff_of_true (by linarith [mul_le_mul_of_nonneg_right h (sqrt_nonneg (1-r))]) (sq_nonneg r)
  have z := mul_nonneg (sub_nonneg.mpr h) (sqrt_nonneg (1-r))
  rw [show b = (s-k)^2 from by unfold b; rw [max_eq_right (sub_nonneg.mpr h)]]
  rw [show (s-k)^2*(1-r) = ((s-k)*sqrt (1-r))^2 by rw [mul_pow,sq_sqrt hp.le],
    sq_le_sq₀ z hr]
  constructor <;> intro u <;> linarith

theorem unequal (s k d y : ℝ) (hd : d < 1) :
    reaches s k d y ↔ s ≤ loss d y k / sqrt (1-d) :=
  (le_div_iff₀ (sqrt_pos.mpr (sub_pos.mpr hd))).symm

noncomputable def threshold (s k : ℝ) :=
  let b := (max 0 (s-k))^2
  if s*k ≤ 1 then (sqrt (b^2+4*b)-b)/2 else max 0 ((s^2-k^2)/(1+s^2))

/-- Global minimum common cap. The two formulas meet at s*k = 1. -/
theorem robustness (s k r : ℝ) (hs : 0 ≤ s) (hk : 0 ≤ k) (hr : 0 ≤ r) (hu : r < 1) :
    allowed s k r r ↔ threshold s k ≤ r := by
  unfold threshold
  dsimp only
  by_cases low : s*k ≤ 1
  · rw [if_pos low]
    by_cases h : r+k^2 ≤ 1
    · exact common s k r hs hk hr hu h
    by_cases hks : s ≤ k
    · rw [max_eq_left (sub_nonpos.mpr hks)]
      norm_num only [show (0:ℝ)^2 = 0 by norm_num,mul_zero,add_zero,sqrt_zero,sub_zero,zero_div]
      refine iff_of_true ⟨0,⟨le_rfl,hr⟩,0,⟨le_rfl,hr⟩,?_⟩ hr
      simpa [reaches,loss] using hks
    have pos : 0 < k := by nlinarith
    have a : 0 ≤ 1-k^2 := by nlinarith
    have b : 1-k^2 < 1 := by nlinarith
    have e : allowed s k (1-k^2) (1-k^2) := by
      refine ⟨_,⟨a,le_rfl⟩,_,⟨a,le_rfl⟩,?_⟩
      rw [reaches,loss,sub_sub_cancel,sqrt_sq hk,mul_self_sqrt a]
      nlinarith
    have t := (common s k _ hs hk a b (by linarith)).mp e
    obtain ⟨d,hd,y,hy,z⟩ := e
    exact iff_of_true ⟨d,⟨hd.1,by linarith [hd.2]⟩,y,⟨hy.1,by linarith [hy.2]⟩,z⟩
      (t.trans (by linarith))
  rw [if_neg low,max_le_iff,and_iff_right hr]
  rcases le_total 1 (r+k^2) with h|h
  · rcases hr.eq_or_lt with e|e
    · subst r
      rw [div_le_iff₀ (by positivity : 0 < 1+s^2),zero_mul,sub_nonpos,sq_le_sq₀ hs hk]
      constructor
      · rintro ⟨a,ha,y,hy,v⟩
        simpa [le_antisymm ha.2 ha.1,le_antisymm hy.2 hy.1,reaches,loss] using v
      · exact fun h => ⟨0,⟨le_rfl,le_rfl⟩,0,⟨le_rfl,le_rfl⟩,by simpa [reaches,loss] using h⟩
    exact interior s k r r hs e hu hk hu.le (by nlinarith)
  have b : 1-k^2 < (s^2-k^2)/(1+s^2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [show 1 < (s*k)^2 by nlinarith]
  apply iff_of_false _ (by linarith)
  rintro ⟨a,ha,y,hy,v⟩
  have hp : 0 < r := by
    by_contra hz
    have zr : r ≤ 0 := le_of_not_gt hz
    have a0 : a = 0 := by linarith [ha.1,ha.2]
    have y0 : y = 0 := by linarith [hy.1,hy.2]
    simp [a0,y0,reaches,loss] at v
    nlinarith
  have p := (confidenceTreatmentThreshold s r k hs hp hu hk).mp
    ⟨y,⟨hy.1,hy.2.trans hu.le⟩,monotone s k r y a hs ha.2 v⟩
  linarith

theorem nonneg (s k : ℝ) : 0 ≤ threshold s k := by
  unfold threshold
  dsimp only
  split
  · apply div_nonneg _ (by norm_num)
    rw [sub_nonneg, ← sq_le_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  · exact le_max_left _ _

theorem zero (s k : ℝ) (hs : 0 ≤ s) (hk : 0 ≤ k) :
    threshold s k = 0 ↔ s ≤ k := by
  rw [le_antisymm_iff,and_iff_left (nonneg s k)]
  rw [← robustness s k 0 hs hk le_rfl zero_lt_one]
  constructor
  · rintro ⟨a,ha,y,hy,v⟩
    simpa [le_antisymm ha.2 ha.1,le_antisymm hy.2 hy.1,reaches,loss] using v
  · exact fun h => ⟨0,⟨le_rfl,le_rfl⟩,0,⟨le_rfl,le_rfl⟩,by simpa [reaches,loss] using h⟩

theorem unequalOptimum :
    allowed 3 (1/2) (7/8) (7/8) ∧ ¬ reaches 3 (1/2) (7/8) (7/8) := by
  constructor
  · rw [robustness _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [threshold]
  · rw [reaches,loss,mul_self_sqrt (by norm_num : (0:ℝ) ≤ 7/8)]
    have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 1-7/8)
    nlinarith [sqrt_nonneg ((1:ℝ)-7/8)]

theorem eitherTest (s t k r : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hr : 0 ≤ r) (hu : r < 1) :
    allowed s k r r ∨ allowed t k r r ↔ min (threshold s k) (threshold t k) ≤ r := by
  rw [robustness _ _ _ hs hk hr hu, robustness _ _ _ ht hk hr hu, min_le_iff]

/-- Convert the normalized loss to the cutoff on the short t scale.
    n and m are square roots of the short and long residual df. -/
theorem cutoff (t n m c d y : ℝ) (hn : 0 < n) (hm : 0 < m) (hd : d < 1) :
    reaches (|t|/n) (c/m) d y ↔
      |t| ≤ n*sqrt d*sqrt y/sqrt (1-d) + c*n*sqrt (1-y)/(m*sqrt (1-d)) := by
  rw [unequal _ _ _ _ hd,div_le_iff₀ hn,loss]
  have : 0 < sqrt (1-d) := sqrt_pos.mpr (by linarith)
  apply iff_of_eq
  congr 1
  field_simp
  ring

end TopicsLean.RobustEndpoint
