module
public import TopicsSampling.ClusterTest
public import TopicsSampling.Endpoints

@[expose] public section
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.Margins
open Logit

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

/-- A single posted contrast. The evaluation rows may be repeated.
    Four signed rows compare two female-minus-male risk differences. -/
noncomputable def posted (L : I → E →L[ℝ] ℝ) (w : I → ℝ) (b : E) :=
  ∑ i, w i * prob (L i b)

noncomputable def row (L : I → E →L[ℝ] ℝ) (w : I → ℝ) (b : E) :=
  ∑ i, w i • (density (L i b) • L i)

theorem derivative (L : I → E →L[ℝ] ℝ) (w : I → ℝ) (b : E) :
    HasFDerivAt (posted L w) (row L w b) b := by
  unfold row posted
  apply HasFDerivAt.fun_sum
  intro i _
  exact ((probabilityDerivative _).comp_hasFDerivAt b (L i).hasFDerivAt).const_smul (w i)

theorem combine (L : I → E →L[ℝ] ℝ) (w v : I → ℝ) (b : E) :
    posted L (w-v) b = posted L w b - posted L v b ∧
    row L (w-v) b = row L w b - row L v b := by
  constructor
  · simp [posted,sub_mul,Finset.sum_sub_distrib]
  · unfold row
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ext t
    simp [sub_mul]

theorem smooth (L : I → E →L[ℝ] ℝ) (w : I → ℝ) :
    Continuous (row L w) := by
  have hc := densityContinuous
  unfold row
  fun_prop

theorem zeroGap (m c d x : ℝ) :
    prob (m+c+x*d) - prob m = 0 ↔ c+x*d = 0 := by
  have inj : Function.Injective prob := by
    intro x y h
    unfold prob at h
    simpa using h
  rw [sub_eq_zero,inj.eq_iff]
  constructor <;> intro h <;> linarith

theorem jointNull (m n c d x y : ℝ) (ne : x ≠ y) :
    (prob (m+c+x*d) - prob m = 0 ∧ prob (n+c+y*d) - prob n = 0) ↔ c = 0 ∧ d = 0 := by
  rw [zeroGap,zeroGap]
  constructor
  · rintro ⟨u,v⟩
    have eq := (mul_eq_zero.mp (by linarith : (x-y)*d = 0)).resolve_left (sub_ne_zero.mpr ne)
    exact ⟨by simpa [eq] using u,eq⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-- Under the joint null, the common intercept and common age slope
    drop out of every gradient of a sex contrast. -/
theorem nullGradient (B U C D : E →L[ℝ] ℝ) (b : E)
    (hc : C b = 0) (hd : D b = 0) (x : ℝ) :
    let M := B + x • U
    let F := M + C + x • D
    HasFDerivAt (fun t => prob (F t) - prob (M t))
      (density (M b) • (C + x • D)) b := by
  intro M F
  have eq : F b = M b := by simp [F,hc,hd]
  have h := ((probabilityDerivative _).comp_hasFDerivAt b F.hasFDerivAt).sub
    ((probabilityDerivative _).comp_hasFDerivAt b M.hasFDerivAt)
  rw [eq,← smul_sub,show F - M = C + x • D by unfold F; abel] at h
  exact h

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι × ℝ} {a : ℕ → Ω → EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι}
    {J : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ} {S : Matrix ι ι ℝ}

noncomputable def statistic (X : ℕ → Ω → EuclideanSpace ℝ ι × ℝ)
    (a : ℕ → Ω → EuclideanSpace ℝ ι) (L : I → EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (w : I → ℝ) (target : ℝ) (n : ℕ) (ω : Ω) :=
  Real.sqrt n * (posted L w (a n ω) - target) /
    Real.sqrt (quad (invInfo X a n ω) (row L w (a n ω)))

theorem contrast (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (model : Binary P (X 0) b) (thirdMom : MemLp (fun ω => (X 0 ω).1) 3 P)
    (pop : ∫ ω, secant (X 0 ω) b b ∂P = J.val)
    (psd : S.PosSemidef) (rep : ∀ t : EuclideanSpace ℝ ι, t ⬝ᵥ S *ᵥ t = ⟪t,J.val t⟫)
    (fit : ∀ᵐ ω ∂P, solves (fun i => X i ω) (fun n => a n ω))
    (ma : ∀ n, AEMeasurable (a n) P)
    (L : I → EuclideanSpace ℝ ι →L[ℝ] ℝ) (w : I → ℝ) (target : ℝ)
    (null : posted L w b = target)
    (pos : 0 < quad J.inv (row L w b)) :
    TendstoInDistribution (statistic X a L w target)
       atTop id (fun _ => P) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun n ω => (statistic X a L w target n ω)^2)
       atTop id (fun _ => P) (EconometricsGuide.Wald.chiSquare 1) := by
  subst target
  have reg := regularOfDesign ind idn model thirdMom pop
  have h : TendstoInDistribution (statistic X a L w (posted L w b))
      atTop id (fun _ => P) (gaussianReal 0 1) :=
    fittedWald reg model fit ma psd rep (F := fun _ => posted L w)
      (G := fun _ => row L w) (fun _ => derivative L w) ((smooth L w).comp continuous_snd)
      (r := fun _ _ => 0) (x := 0) (fun _ => aemeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds) pos
  exact ⟨h,Ratio.changeLaw (h.continuous_comp (g := fun z => z^2) (by fun_prop))
    LinearScore.squareLaw⟩

end TopicsSampling.Margins
