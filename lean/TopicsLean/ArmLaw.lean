import TopicsLean.Projection
import TopicsLean.StratumLaw

namespace TopicsLean.ArmLaw
open Finset StratumLaw

variable {S : Type*} [Fintype S] {V : Submodule ℝ (S → ℝ)}
    {q p f u v a : S → ℝ} {τ ρ : ℝ}

noncomputable def avg (r x : S → ℝ) := ∑ s, r s * x s
noncomputable def spread (r x : S → ℝ) := ∑ s, r s * (x s - avg r x)^2
noncomputable def group (q p : S → ℝ) (ρ : ℝ) := fun s => q s * p s / ρ

/-- q is the covariate law, p the treatment probability, f the fitted
    linear projection. With p binary the same setup covers empirical rows. -/
structure Law (V : Submodule ℝ (S → ℝ)) (q p f : S → ℝ) (ρ : ℝ) : Prop where
  mass : ∑ s, q s = 1
  nonneg : ∀ s, 0 ≤ q s
  prob : ∀ s, 0 ≤ p s ∧ p s ≤ 1
  share : avg q p = ρ
  lo : 0 < ρ
  hi : ρ < 1
  intercept : (fun _ => 1) ∈ V
  proj : projects V q p f

noncomputable def treated (q p : S → ℝ) (ρ : ℝ) := group q p ρ
noncomputable def controls (q p : S → ℝ) (ρ : ℝ) := group q (fun s => 1-p s) (1-ρ)
noncomputable def rank (q p f : S → ℝ) := ∑ s, q s * residual (p s) (f s)
noncomputable def within (q p f : S → ℝ) (ρ : ℝ) :=
  ρ * spread (treated q p ρ) f + (1-ρ) * spread (controls q p ρ) f

variable (h : Law V q p f ρ)
include h

theorem masses :
    (∑ s, treated q p ρ s) = 1 ∧ (∑ s, controls q p ρ s) = 1 := by
  have hp : ∑ s, q s * p s = ρ := h.share
  simp only [treated,controls,group,← sum_div,mul_sub,mul_one,sum_sub_distrib,
    h.mass,hp,div_self h.lo.ne',div_self (sub_pos.mpr h.hi).ne',and_self]

theorem arms (s : S) :
    ρ * treated q p ρ s = q s * p s ∧ (1-ρ) * controls q p ρ s = q s * (1-p s) := by
  simp only [treated,controls,group,mul_div_cancel₀ _ h.lo.ne',
    mul_div_cancel₀ _ (sub_pos.mpr h.hi).ne',and_self]

/-- The unconditional contrast averages its treated and untreated
    versions with the actual shares, for any effect function. -/
theorem total (x : S → ℝ) :
    avg q x = ρ * avg (treated q p ρ) x + (1-ρ) * avg (controls q p ρ) x := by
  simp only [avg,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [← mul_assoc,← mul_assoc, (arms h s).1,(arms h s).2]
  ring

theorem moments :
    avg q f = ρ ∧ avg q (fun s => f s ^ 2) = ρ * avg (treated q p ρ) f ∧
    rank q p f = ρ * (1 - avg (treated q p ρ) f) := by
  have i := h.proj.2 _ h.intercept
  have z := h.proj.2 _ h.proj.1
  have hp : ∑ s, q s * p s = ρ := h.share
  have e : ρ * avg (treated q p ρ) f = ∑ s, q s * p s * f s := by
    rw [avg,mul_sum]
    exact sum_congr rfl fun s _ => by rw [← mul_assoc,(arms h s).1]
  have r (s : S) : q s * residual (p s) (f s) =
      q s*p s - q s*p s*f s - q s*(p s-f s)*f s := by
    unfold StratumLaw.residual variance
    ring
  rw [show rank q p f = ρ - ρ * avg (treated q p ρ) f by
    simp only [rank,r,sum_sub_distrib,z,hp,e,sub_zero]]
  refine ⟨?_,?_,by ring⟩
  · simp only [mul_one,mul_sub,sum_sub_distrib,hp] at i
    exact (sub_eq_zero.mp i).symm
  · simp only [mul_sub,sub_mul,sum_sub_distrib] at z
    rw [e]
    simpa [avg,sq,mul_assoc] using (sub_eq_zero.mp z).symm

theorem centered :
    spread q f = ρ * (1-ρ) * (avg (treated q p ρ) f - avg (controls q p ρ) f) ∧
    rank q p f + spread q f = ρ * (1-ρ) := by
  obtain ⟨m,s,r⟩ := moments h
  have y := total h f
  rw [m] at y
  have z : spread q f = ρ * avg (treated q p ρ) f - ρ^2 := by
    have ex (j : S) : q j * (f j - avg q f)^2 =
        q j * f j^2 - 2*ρ*(q j*f j) + ρ^2*q j := by rw [m];ring
    unfold spread
    simp_rw [ex]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
    unfold avg at m s
    rw [s,m,h.mass]
    simp only [avg]
    ring
  rw [z,r]
  constructor
  · linear_combination -ρ*y
  · ring

theorem geometry :
    within q p f ρ = rank q p f * (avg (treated q p ρ) f - avg (controls q p ρ) f) := by
  let t := treated q p ρ
  let c := controls q p ρ
  have second (r : S → ℝ) (hr : ∑ s, r s = 1) :
      spread r f = avg r (fun s => f s^2) - (avg r f)^2 := by
    have e (s : S) : r s*(f s-avg r f)^2 =
        r s*f s^2 - 2*avg r f*(r s*f s) + avg r f^2*r s := by ring
    simp only [spread,e,sum_add_distrib,sum_sub_distrib,← mul_sum,hr]
    unfold avg
    ring
  have mean : ρ = ρ * avg t f + (1-ρ) * avg c f := (moments h).1.symm.trans (total h f)
  have ss := (total h (fun s => f s^2)).symm.trans (moments h).2.1
  unfold within
  rw [second _ (masses h).1,second _ (masses h).2,(moments h).2.2]
  dsimp [t,c] at mean
  linear_combination ss + avg (controls q p ρ) f * mean

theorem nondegenerate :
    0 < within q p f ρ ↔ 0 < rank q p f ∧ 0 < spread q f := by
  have hr : 0 ≤ rank q p f := by
    apply sum_nonneg
    intro s _
    exact mul_nonneg (h.nonneg s) (add_nonneg (mul_nonneg (h.prob s).1
      (sub_nonneg.mpr (h.prob s).2)) (sq_nonneg _))
  have hx := mul_pos h.lo (sub_pos.mpr h.hi)
  rw [geometry h,(centered h).1,mul_pos_iff_of_pos_left hx,mul_pos_iff]
  simp [not_lt.mpr hr]

theorem overlap (both : ∀ s, 0 < p s ∧ p s < 1) : 0 < rank q p f := by
  have pos : ∃ s, 0 < q s := by
    by_contra! hn
    have e : (∑ i, q i) ≤ 0 := sum_nonpos fun i _ => hn i
    rw [h.mass] at e
    norm_num at e
  obtain ⟨s,hs⟩ := pos
  have hr (i : S) : 0 < StratumLaw.residual (p i) (f i) :=
    add_pos_of_pos_of_nonneg (mul_pos (both i).1 (sub_pos.mpr (both i).2)) (sq_nonneg _)
  exact sum_pos' (fun i _ => mul_nonneg (h.nonneg i) (hr i).le)
    ⟨s,mem_univ _,mul_pos hs (hr s)⟩

theorem constantScore (flat : ∀ s, f s = ρ) :
    within q p f ρ = 0 ∧ rank q p f = ρ*(1-ρ) := by
  have avgρ (r : S → ℝ) (hr : ∑ s, r s = 1) : avg r f = ρ := by
    simp only [avg,flat,← sum_mul,hr,one_mul]
  rw [geometry h,(moments h).2.2,avgρ _ (masses h).1,avgρ _ (masses h).2,sub_self,mul_zero]
  exact ⟨rfl,rfl⟩

end TopicsLean.ArmLaw
