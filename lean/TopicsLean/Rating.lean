import Mathlib

namespace TopicsLean.Rating
open MeasureTheory

/-- Chapter 38, equality in the population bound. Covers a single
    endpoint too. Work directly with the second centered moment. -/
theorem bounded {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (a b m : ℝ) (ix : Integrable X P)
    (iv : Integrable (fun z => (X z-m)^2) P)
    (mean : (∫ z, X z ∂P) = m) (bounds : ∀ᵐ z ∂P, a ≤ X z ∧ X z ≤ b) :
    let V := ∫ z, (X z-m)^2 ∂P
    V ≤ (m-a)*(b-m) ∧
    (V = (m-a)*(b-m) ↔ ∀ᵐ z ∂P, X z = a ∨ X z = b) := by
  intro V
  let f := fun z => (X z-a)*(b-X z)
  have pos : 0 ≤ᵐ[P] f := by
    filter_upwards [bounds] with z h
    exact mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
  have eq : f = fun z => (m-a)*(b-m)+(a+b-2*m)*(X z-m)-(X z-m)^2 := by
    funext z; unfold f; ring
  have h : Integrable (fun z => (a+b-2*m)*(X z-m)) P := (ix.sub (integrable_const m)).const_mul (a+b-2*m)
  have g : Integrable (fun z => (m-a)*(b-m)+(a+b-2*m)*(X z-m)) P := (integrable_const (μ:=P) ((m-a)*(b-m))).add h
  have hi : Integrable f P := by rw [eq]; exact g.sub iv
  have diff : (∫ z, f z ∂P) = (m-a)*(b-m)-V := by
    rw [eq,integral_sub g iv,integral_add (integrable_const _) h,integral_const_mul (a+b-2*m),
        integral_sub ix (integrable_const _),mean]
    simp [V]
  refine ⟨sub_nonneg.mp (diff ▸ integral_nonneg_of_ae pos : 0 ≤ (m-a)*(b-m)-V), ?_⟩
  rw [eq_comm,← sub_eq_zero,← diff,integral_eq_zero_iff_of_nonneg_ae pos hi]
  simp [Filter.EventuallyEq,f,mul_eq_zero,sub_eq_zero,eq_comm]

theorem endpoints (a b m : ℝ) (ab : a < b) (lo : a ≤ m) (hi : m ≤ b) :
    let p := (m-a)/(b-a)
    p ∈ Set.Icc (0:ℝ) 1 ∧ (1-p)*a+p*b=m ∧
      (1-p)*(a-m)^2+p*(b-m)^2=(m-a)*(b-m) := by
  intro p
  have h := sub_pos.mpr ab
  refine ⟨⟨div_nonneg (sub_nonneg.mpr lo) h.le, (div_le_one h).mpr (by linarith)⟩,?_,?_⟩
  all_goals unfold p; field_simp; ring

/-- Squared SD envelope and squared coefficient-of-variation envelope.
    The gaps vanish at 4 and 7/4 respectively. -/
theorem peaks (m : ℝ) (hm : 0 < m) :
    9-(m-1)*(7-m) = (m-4)^2 ∧
    9/7-(m-1)*(7-m)/m^2 = (4*m-7)^2/(7*m^2) := by
  constructor
  · ring
  · field_simp; ring

/-- Translate integer ratings 1,...,7 down to 0,...,6. Every interior
    observation subtracts its loss divided by n from the population bound. -/
def loss (x : ℕ) : ℝ := (x:ℝ)*(6-x)

theorem combine (a b : ℕ) (ha : a ≤ 6) (hb : b ≤ 6) :
    loss ((a+b)%6) ≤ loss a + loss b := by
  by_cases h : a+b < 6
  · rw [Nat.mod_eq_of_lt h]
    unfold loss
    push_cast
    nlinarith [show 0 ≤ (a:ℝ)*b by positivity]
  by_cases t : a+b=12
  · have := show a=6 by omega
    have := show b=6 by omega
    subst a; subst b; norm_num [loss]
  have eq : (a+b)%6=a+b-6 := by omega
  rw [eq]
  unfold loss
  rw [Nat.cast_sub (by omega)]
  push_cast
  have h₁ : (a:ℝ) ≤ 6 := by exact_mod_cast ha
  have h₂ : (b:ℝ) ≤ 6 := by exact_mod_cast hb
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem minimal (xs : List ℕ) (hs : ∀ x ∈ xs, x ≤ 6) :
    loss (xs.sum % 6) ≤ (xs.map loss).sum := by
  induction xs with
  | nil => norm_num [loss]
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons]
    have eq : (x+xs.sum)%6 = (x+xs.sum%6)%6 := by omega
    rw [eq]
    exact (combine _ _ (hs x (by simp)) (by omega)).trans
      (add_le_add_left (ih (fun i hi => hs i (by simp [hi]))) _)

theorem attainable (n S : ℕ) (bound : S ≤ 6*n) :
    ∃ xs : List ℕ, xs.length=n ∧ xs.sum=S ∧ (∀ x ∈ xs, x ≤ 6) ∧
      (xs.map loss).sum = loss (S%6) := by
  induction n generalizing S with
  | zero =>
    have : S = 0 := by omega
    subst S; exact ⟨[],by norm_num [loss]⟩
  | succ n ih =>
    by_cases h : S < 6
    · obtain ⟨xs,hx,hz,hu,he⟩ := ih 0 (by omega)
      refine ⟨S::xs,by simp [hx],by simp [hz],?_,?_⟩
      · simpa using And.intro (show S ≤ 6 by omega) hu
      · simp [he,Nat.mod_eq_of_lt h,loss]
    obtain ⟨xs,hx,hz,hu,he⟩ := ih (S-6) (by omega)
    refine ⟨6::xs,by simp [hx],by simp [hz]; omega,?_,?_⟩
    · simpa using hu
    · have hmod : (S-6)%6=S%6 := by omega
      simp [he,hmod,loss]

theorem total (xs : List ℕ) (m : ℝ) :
    (xs.map (fun x : ℕ => ((x:ℝ)+1-m)^2)).sum + (xs.map loss).sum =
    (xs.length:ℝ)*(m-1)^2+(8-2*m)*(xs.sum:ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    unfold loss at *
    linarith only [ih]

/-- A free group-specific rescaling of cutpoints and locations can hide
    an arbitrary positive change in latent dispersion. -/
theorem rescale (θ μ σ a b : ℝ) (ha : 0 < a) :
    ((a*θ+b)-(a*μ+b))/(a*σ) = (θ-μ)/σ := by
  rw [show a*θ+b-(a*μ+b)=a*(θ-μ) by ring, mul_div_mul_left _ _ ha.ne']

theorem anchored (θ φ μ ν σ τ : ℝ) (h : θ < φ) (s : 0 < σ) (t : 0 < τ)
    (l : (θ-μ)/σ = (θ-ν)/τ) (u : (φ-μ)/σ = (φ-ν)/τ) :
    σ=τ ∧ μ=ν := by
  field_simp at l u
  have eq : (φ-θ)*(τ-σ) = 0 := by linarith
  have e := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_pos.mpr h).ne')
  subst τ
  exact ⟨rfl,by nlinarith⟩

/-- At every feasible total S above the floor, this is the sharp sum
    of squared deviations. Divide by n or n-1 as appropriate. -/
theorem sharp (n S : ℕ) (hS : S ≤ 6*n) (m : ℝ) (hm : (n:ℝ)*(m-1) = S) :
    let valid := fun xs : List ℕ => xs.length = n ∧ xs.sum=S ∧ ∀ x ∈ xs, x ≤ 6
    let ss := fun xs : List ℕ => (xs.map (fun x : ℕ => ((x:ℝ)+1-m)^2)).sum
    IsGreatest (ss '' {xs | valid xs}) ((n:ℝ)*(m-1)*(7-m)-loss (S%6)) := by
  intro valid ss
  have eq (xs : List ℕ) (h : valid xs) : ss xs + (xs.map loss).sum =
      (n:ℝ)*(m-1)*(7-m) := by
    unfold ss
    rw [total,h.1,h.2.1,← hm]
    ring
  constructor
  · obtain ⟨xs,hn,hs,hu,he⟩ := attainable n S hS
    have h : valid xs := ⟨hn,hs,hu⟩
    exact ⟨xs,h,by linarith only [eq xs h,he]⟩
  · rintro _ ⟨xs,h,rfl⟩
    have hv : valid xs := h
    have hl := minimal xs hv.2.2
    rw [hv.2.1] at hl
    linarith only [eq xs hv,hl]

end TopicsLean.Rating
