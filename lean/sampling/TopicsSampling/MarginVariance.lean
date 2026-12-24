module
public import TopicsSampling.ClusterTest
public import TopicsSampling.Endpoints
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section
open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix
open scoped Topology

namespace TopicsSampling.Margins

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

theorem difference (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    Var[X - Y; P] = Var[X; P] + Var[Y; P] - 2 * cov[X,Y; P] := by
  rw [variance_sub hx hy]
  ring

theorem bounds (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    |cov[X,Y; P]| ≤ Real.sqrt (Var[X; P]) * Real.sqrt (Var[Y; P]) := by
  have q (t : ℝ) : 0 ≤ Var[X; P]*(t*t) + 2*cov[X,Y; P]*t + Var[Y; P] := by
    have h := variance_nonneg ((fun ω => t*X ω)+Y) P
    rw [variance_add (hx.const_mul t) hy,variance_const_mul,covariance_const_mul_left] at h
    linarith
  have hd := discrim_le_zero q
  unfold discrim at hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (variance_nonneg _ _),Real.sq_sqrt (variance_nonneg _ _)]
  linarith

/-- This bound allows singular covariance and zero marginal variance. -/
theorem triangle (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    Real.sqrt (Var[X - Y; P]) ≤ Real.sqrt (Var[X; P]) + Real.sqrt (Var[Y; P]) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (variance_nonneg _ _),difference hx hy,add_sq,
      Real.sq_sqrt (variance_nonneg _ _),Real.sq_sqrt (variance_nonneg _ _)]
  linarith [(abs_le.mp (bounds hx hy)).1]

theorem disjoint (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (x y z : ℝ) (hz : 0 ≤ z)
    (sep : Disjoint (Set.Icc (x-z*Real.sqrt (Var[X; P])) (x+z*Real.sqrt (Var[X; P])))
      (Set.Icc (y-z*Real.sqrt (Var[Y; P])) (y+z*Real.sqrt (Var[Y; P])))) :
    z * Real.sqrt (Var[X-Y; P]) < |x-y| := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (triangle hx hy) hz)
  by_contra! h
  obtain ⟨l,r⟩ := abs_le.mp h
  have u : 0 ≤ z * Real.sqrt (Var[X; P]) := by positivity
  have v : 0 ≤ z * Real.sqrt (Var[Y; P]) := by positivity
  rw [Set.disjoint_left] at sep
  refine @sep (max (x-z*Real.sqrt (Var[X; P])) (y-z*Real.sqrt (Var[Y; P]))) ?_ ?_
  · exact ⟨le_max_left _ _,max_le (by linarith) (by linarith)⟩
  · exact ⟨le_max_right _ _,max_le (by linarith) (by linarith)⟩

theorem smaller (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    Var[X-Y; P] < min (Var[X; P]) (Var[Y; P]) ↔
    max (Var[X; P]) (Var[Y; P]) < 2*cov[X,Y; P] := by
  rw [difference hx hy,lt_min_iff,max_lt_iff]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem recover (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    cov[X,Y; P] / (Real.sqrt (Var[X; P]) * Real.sqrt (Var[Y; P])) =
    (Var[X; P] + Var[Y; P] - Var[X-Y; P]) /
      (2 * Real.sqrt (Var[X; P]) * Real.sqrt (Var[Y; P])) := by
  rw [difference hx hy]
  ring

end TopicsSampling.Margins
