module
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace TopicsSampling.Frugal
noncomputable section

def prob (x : ℝ) := 1/(1+exp (3/10-2*x/5))
def history (a x e : ℝ) := 3/10+x/2-a/5-x*a/10+e
def index (a b l : ℝ) := a+2*b+l/2+a*b+a*l/5+4*a*b*l/5
def response (a b x e u r s : ℝ) :=
  index a b (history a x e) + r*x+s*(r*e+s*u)

theorem direct (a b x e u r s : ℝ) :
    let l := history a x e
    response a b x e u r s =
      index a b l + r*(1-s*(1/2-a/10))*x+s*r*(l-(3/10-a/5))+s^2*u := by
  dsimp [response,history]
  ring

theorem edge (a r s : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 < r*(1-s*(1/2-a/10)) := by
  apply mul_pos hr
  nlinarith

theorem contrast (a x e u r s : ℝ) :
    response a 1 x e u r s - response a 0 x e u r s =
      2 + a + 4*a*history a x e/5 := by
  unfold response index
  ring

theorem averageShock (a x r s : ℝ) :
    (∫ e, ∫ u, response a 1 x e u r s - response a 0 x e u r s
      ∂gaussianReal 0 1 ∂gaussianReal 0 1) = 2 + a + 4*a*history a x 0/5 := by
  have i : Integrable (fun e => e) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have eq (e u : ℝ) : response a 1 x e u r s - response a 0 x e u r s =
      (2 + a + 4*a*history a x 0/5)+(4*a/5)*e := by
    rw [contrast]
    unfold history
    ring
  simp only [eq,integral_const,probReal_univ,one_smul]
  rw [integral_add (integrable_const _) (i.const_mul _),integral_const_mul,
    integral_id_gaussianReal,integral_const,probReal_univ]
  simp

def gain (x : ℝ) := 1+4/5*(1/10+2/5*x)

theorem finiteGain : Integrable (fun x => prob x * gain x) (gaussianReal 0 1) := by
  have i : Integrable (fun x => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have g : Integrable gain (gaussianReal 0 1) :=
    (integrable_const _).add (((integrable_const _).add (i.const_mul _)).const_mul _)
  refine g.bdd_mul (c := 1) (by apply Measurable.aestronglyMeasurable; unfold prob; fun_prop) ?_
  filter_upwards with x
  unfold prob
  rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  linarith [exp_pos (3/10-2*x/5)]

def atFirst (a x r s : ℝ) :=
  ∫ e, ∫ u, response a 1 x e u r s - response a 0 x e u r s
    ∂gaussianReal 0 1 ∂gaussianReal 0 1

/-- Intervene at the second decision only. Mix over the natural first
    assignment and integrate over the baseline standard normal. -/
theorem population (r s : ℝ) :
    (∫ x, (1-prob x)*atFirst 0 x r s+prob x*atFirst 1 x r s ∂gaussianReal 0 1) =
      2 + ∫ x, prob x * gain x ∂gaussianReal 0 1 := by
  have h (x : ℝ) : (1-prob x)*atFirst 0 x r s+prob x*atFirst 1 x r s =
      2+prob x*gain x := by
    unfold atFirst
    rw [averageShock,averageShock]
    unfold history gain
    ring
  simp_rw [h]
  rw [integral_add (integrable_const _) finiteGain,integral_const,probReal_univ,one_smul]

end
end TopicsSampling.Frugal
