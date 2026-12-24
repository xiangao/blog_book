import TopicsLean.ProxyFit
import TopicsLean.ProxyPopulation

namespace TopicsLean.Proxies
open Finset

variable {I : Type*} [Fintype I]

def design (a x z h : I → ℝ) :=
  ∃ u b d v : ℝ, ∀ i, h i = u + b*a i + d*x i + v*z i

def moments (q a x z r : I → ℝ) := ∀ h, design a x z h → cross q h r = 0

/-- The four entries of each estimating function suffice to test every
    linear combination of the columns. -/
theorem four (q a x z r : I → ℝ) : moments q a x z r ↔
    cross q 1 r = 0 ∧ cross q a r = 0 ∧ cross q x r = 0 ∧ cross q z r = 0 := by
  constructor
  · intro e
    exact ⟨e _ ⟨1,0,0,0,by simp⟩, e _ ⟨0,1,0,0,by simp⟩,
      e _ ⟨0,0,1,0,by simp⟩, e _ ⟨0,0,0,1,by simp⟩⟩
  rintro ⟨p,j,k,l⟩ h ⟨u,b,d,v,t⟩
  have id : cross q h r =
      u*cross q 1 r+b*cross q a r+d*cross q x r+v*cross q z r := by
    unfold cross
    rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [t,Pi.one_apply]; ring
  rw [id,p,j,k,l]; ring

omit [Fintype I] in
/-- The fitted proxy can replace the fourth instrument in both directions. -/
theorem replaceColumn (a x z s : I → ℝ) (u b d v : ℝ)
    (fit : ∀ i, s i = u+b*a i+d*x i+v*z i) (rank : v ≠ 0) :
    design a x s = design a x z := by
  funext h
  apply propext
  constructor <;> rintro ⟨j,k,l,m,t⟩
  · exact ⟨j+m*u,k+m*b,l+m*d,m*v,fun i => by rw [t,fit]; ring⟩
  · exact ⟨j-m/v*u,k-m/v*b,l-m/v*d,m/v,fun i => by rw [t,fit]; field_simp; ring⟩

/-- R is the structural IV residual. The fitted-regressor residual is
    R + c*(W-S). Retaining X preserves exact equality of the solutions. -/
theorem lagEquations (q a x z w s r : I → ℝ) (u b d v c : ℝ)
    (fit : ∀ i, s i = u+b*a i+d*x i+v*z i) (rank : v ≠ 0)
    (first : moments q a x z (w-s)) :
    moments q a x s (r+c • (w-s)) ↔ moments q a x z r := by
  unfold moments
  rw [replaceColumn a x z s u b d v fit rank]
  have e (h : I → ℝ) (t : design a x z h) :
      cross q h (r+c • (w-s)) = cross q h r := by
    have id : cross q h (r+c • (w-s)) = cross q h r+c*cross q h (w-s) := by
      unfold cross
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [id,first h t,mul_zero,add_zero]
  exact ⟨fun p h t => (e h t).symm.trans (p h t),fun p h t => (e h t).trans (p h t)⟩

/-- Differentiate one combined test of the second block. The fourth
    regressor S and hence the instrument H move with the first stage.
    E is the second-stage residual at zero and T its negative derivative. -/
theorem blockDerivative (q h e : I → ℝ → ℝ) (dq dh t : I → ℝ)
    (p : ∀ i, HasDerivAt (q i) (dq i) 0)
    (j : ∀ i, HasDerivAt (h i) (dh i) 0)
    (k : ∀ i, HasDerivAt (e i) (-t i) 0) :
    HasDerivAt (fun y => ∑ i, q i y*h i y*e i y)
      (cross dq (fun i => h i 0) (fun i => e i 0) +
       cross (fun i => q i 0) dh (fun i => e i 0) -
       cross (fun i => q i 0) (fun i => h i 0) t) 0 := by
  have a := HasDerivAt.sum (u:=univ) fun i _ => ((p i).mul (j i)).mul (k i)
  convert a using 1
  unfold cross
  rw [← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Solve the treatment row of the differentiated stacked system.
    H is the dual instrument for treatment. Its derivative lies in
    the first-stage span. The two score contributions use the same
    case-weight direction dq. This also covers unit-vector shocks. -/
theorem lagInfluence (q dq a x z w s r h dh ds : I → ℝ) (u b d v c : ℝ)
    (fit : ∀ i, s i = u+b*a i+d*x i+v*z i) (rank : v ≠ 0)
    (root : moments q a x s (r+c • (w-s))) (moves : design a x z dh)
    (h₀ : cross q h 1 = 0) (h₁ : cross q h a = 1)
    (h₂ : cross q h x = 0) (h₃ : cross q h s = 0)
    (du db dd dc : ℝ)
    (first : cross dq h (w-s) - cross q h ds = 0)
    (second : cross dq h (r+c • (w-s)) + cross q dh (r+c • (w-s)) -
      cross q h (fun i => du+db*a i+dd*x i+dc*s i+c*ds i) = 0) :
    db = cross dq h r := by
  rw [← replaceColumn a x z s u b d v fit rank] at moves
  have p : cross dq h (r+c • (w-s)) = cross dq h r + c*cross dq h (w-s) := by
    unfold cross
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  have m : cross q h (fun i => du+db*a i+dd*x i+dc*s i+c*ds i) =
      du*cross q h 1+db*cross q h a+dd*cross q h x+dc*cross q h s+c*cross q h ds := by
    unfold cross
    rw [mul_sum,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.one_apply]; ring
  rw [p,root dh moves,m,h₀,h₁,h₂,h₃,sub_eq_zero.mp first] at second
  linarith

omit [Fintype I] in
/-- A constant lag makes its column dependent on the intercept. -/
theorem constantLag (a x z : I → ℝ) (z₀ : ℝ) (fixed : ∀ i, z i = z₀)
    (u b d v : ℝ) : ∃ v' : ℝ, v' ≠ v ∧ ∃ u' : ℝ, ∀ i,
    u'+b*a i+d*x i+v'*z i = u+b*a i+d*x i+v*z i :=
  ⟨v+1,by linarith,u-z₀,fun i => by rw [fixed]; ring⟩

omit [Fintype I] in
/-- At zero partial relevance one can change the treatment slope while
    leaving the fitted outcome unchanged whenever b is nonzero. -/
theorem noRelevance (a x s : I → ℝ) (u b d : ℝ)
    (fit : ∀ i, s i = u+b*a i+d*x i) (hb : b ≠ 0) (p t r c : ℝ) :
    ∃ t' : ℝ, t' ≠ t ∧ ∃ p' r' c' : ℝ, ∀ i,
      p'+t'*a i+r'*x i+c'*s i = p+t*a i+r*x i+c*s i :=
  ⟨t-b,by intro h; apply hb; linarith,p-u,r-d,c+1,fun i => by rw [fit]; ring⟩

/-- Structural interventions with shocks fixed. The earlier outcome
    can respond to the lag despite being invariant to later treatment. -/
theorem lagEffects (u x e f k l z a : ℝ) :
    let w := fun z : ℝ => 1.5*u + 0.5*x + e + k*z
    let y := fun z a : ℝ => w z + 2.5*u + 2.5*x + 3*a + f + l*z
    w 1 - w 0 = k ∧ y z 1 - y z 0 = 3 ∧ y 1 a - y 0 a = k+l := by
  dsimp; constructor
  · ring
  · constructor <;> ring

/-- An innovation in U₂ can drive current selection and the outcome
    with no loading on W. The first reduced form is for U₁. The second
    latent projection adds j on A and h on Z. -/
theorem innovation (β b v j h : ℝ) (rank : v ≠ 0) :
    β+4*b+2.5*j - (4*v+2.5*h)/(1.5*v)*(1.5*b) - β =
      2.5*(j-h*b/v) := by field_simp; ring

open MeasureTheory

/-- For either conditional distribution P z of U, a bounded step
    function on three disjoint sets can have mean zero. The same
    coefficients work for both laws and are nonzero on positive mass. -/
theorem binaryKernel {Ω : Type*} [MeasurableSpace Ω] (P : Bool → Measure Ω)
    [∀ z, IsProbabilityMeasure (P z)] (E : Fin 3 → Set Ω)
    (meas : ∀ i, MeasurableSet (E i)) (disj : Pairwise (Function.onFun Disjoint E))
    (mass : ∀ i, ∃ z, P z (E i) ≠ 0) :
    ∃ g : Ω → ℝ, (∀ z, Integrable g (P z) ∧ (∫ x, g x ∂P z) = 0) ∧
      ∃ z, ¬ g =ᵐ[P z] 0 := by
  classical
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Bool → ℝ) :=
    { toFun := fun a z => ∑ i, a i * (P z).real (E i)
      map_add' := fun a b => by funext z; simp [add_mul,sum_add_distrib]
      map_smul' := fun c a => by funext z; simp [mul_sum,mul_assoc] }
  obtain ⟨a,ha,na⟩ : ∃ a, T a = 0 ∧ a ≠ 0 := by
    by_contra! h
    apply binaryIncomplete T
    intro x y eq
    exact sub_eq_zero.mp (h (x-y) (by rw [map_sub,eq,sub_self]))
  let f (i : Fin 3) := (E i).indicator (fun _ => a i)
  have int (z : Bool) (i : Fin 3) : Integrable (f i) (P z) :=
    (integrable_const _).indicator (meas i)
  refine ⟨fun x => ∑ i, f i x,fun z => ⟨integrable_finset_sum _ (fun i _ => int z i),?_⟩,?_⟩
  · rw [integral_finset_sum _ (fun i _ => int z i)]
    refine Eq.trans ?_ (congrFun ha z)
    change _ = ∑ i, a i * (P z).real (E i)
    exact sum_congr rfl fun i _ => by
      simp [f, integral_indicator (meas i),setIntegral_const,mul_comm]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp na
    obtain ⟨z,hz⟩ := mass i
    refine ⟨z,fun eq => hz (measure_mono_null ?_ (ae_iff.mp eq))⟩
    intro x hx zero
    have h : (∑ j, f j x) = a i := by
      rw [sum_eq_single i]
      · simp [f,hx]
      · intro j _ neq
        exact Set.indicator_of_not_mem (Set.disjoint_left.mp (disj neq.symm) hx) _
      · simp
    exact hi (h.symm.trans zero)

/-- Coordinates are U₁, its innovation, the shock to Z, the shock
    to A and the error in W. Independent unit-variance shocks suffice.
    Put U₂=U₁+innovation, Z=U₁+shock and A=Z+U₂+shock. The two error-free
    reduced forms below allow independent noise in Y as well. -/
theorem twoPeriods :
    let u : Loading := ![1,0,0,0,0]
    let t : Loading := ![1,1,0,0,0]
    let z : Loading := ![1,0,1,0,0]
    let a : Loading := ![2,1,1,1,0]
    let w := (1.5:ℝ) • u + ![0,0,0,0,1]
    let y := w + (2.5:ℝ) • t + (3:ℝ) • a
    let s := (3/10:ℝ) • a + (3/10:ℝ) • z
    let fit := (24/5:ℝ) • a - (7/10:ℝ) • z
    dot a a * dot z z - dot a z ^ 2 = 5 ∧
    dot (w-s) a = 0 ∧ dot (w-s) z = 0 ∧
    dot (y-fit) a = 0 ∧ dot (y-fit) z = 0 ∧
    (24/5:ℝ) - (-7/10)/(3/10)*(3/10) = 11/2 := by
  norm_num [dot,Fin.sum_univ_succ]

end TopicsLean.Proxies
