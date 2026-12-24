module
public import TopicsSampling.Ratio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace TopicsSampling.Count
noncomputable section

def mass (x : ℕ → ℝ) (n : ℕ) (b : ℝ) :=
  (∑ i ∈ range n, exp (b*x i))/n

def first (x : ℕ → ℝ) (n : ℕ) (b : ℝ) :=
  (∑ i ∈ range n, x i*exp (b*x i))/n

def gap (x : ℕ → ℝ) (n : ℕ) (r b : ℝ) :=
  first x n b - r*mass x n b

def scaled (x : ℕ → ℝ) (n : ℕ) (r b : ℝ) :=
  (∑ i ∈ range n, (x i-r)*exp (b*(x i-r)))/n

theorem shift (x : ℕ → ℝ) (n : ℕ) (r b : ℝ) :
    scaled x n r b = gap x n r b * exp (-(b*r)) := by
  unfold scaled gap first mass
  rw [← mul_div_assoc,← sub_div,div_mul_eq_mul_div,mul_sum,← sum_sub_distrib,sum_mul]
  congr 1
  apply sum_congr rfl
  intros
  rw [mul_sub,exp_sub,exp_neg,div_eq_mul_inv]
  ring

theorem stricter {x : ℕ → ℝ} {n : ℕ} {r : ℝ}
    (hn : 0 < n) (varies : ∃ i ∈ range n, x i ≠ r) :
    StrictMono (scaled x n r) := by
  intro u v huv
  have step (a : ℝ) (ha : a ≠ 0) : a * exp (u*a) < a * exp (v*a) := by
    rcases ha.lt_or_gt with h|h
    · exact mul_lt_mul_of_neg_left (exp_lt_exp.mpr (mul_lt_mul_of_neg_right huv h)) h
    exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_right huv h)) h
  obtain ⟨i,hi,ne⟩ := varies
  refine div_lt_div_of_pos_right (sum_lt_sum (fun j _ => ?_)
    ⟨i,hi,step _ (sub_ne_zero.mpr ne)⟩) (by positivity)
  by_cases hz : x j = r
  · simp [hz]
  exact (step _ (sub_ne_zero.mpr hz)).le

/-- Bracket the slope by comparing the tilted design mean to the
    outcome-weighted mean. No full-rank assumption on the sample is needed. -/
theorem bracket {x : ℕ → ℝ} {n : ℕ} {r l u : ℝ} (hn : 0 < n) (h : l < u)
    (lo : gap x n r l < 0) (hi : 0 < gap x n r u) :
    (∃! b, gap x n r b = 0) ∧ ∀ b, gap x n r b = 0 → l < b ∧ b < u := by
  have a : scaled x n r l < 0 := by rw [shift]; exact mul_neg_of_neg_of_pos lo (exp_pos _)
  have c : 0 < scaled x n r u := by rw [shift]; exact mul_pos hi (exp_pos _)
  have varies : ∃ i ∈ range n, x i ≠ r := by
    by_contra! bad
    have e : scaled x n r l = 0 := by
      unfold scaled
      rw [sum_eq_zero (fun i hi => by simp [bad i hi]),zero_div]
    exact a.ne e
  have m := stricter hn varies
  have ct : Continuous (scaled x n r) := by unfold scaled; fun_prop
  obtain ⟨b,_,hb⟩ := intermediate_value_Icc h.le ct.continuousOn ⟨a.le,c.le⟩
  have eq (t : ℝ) : scaled x n r t = 0 ↔ gap x n r t = 0 := by
    rw [shift,mul_eq_zero,or_iff_left (exp_pos _).ne']
  refine ⟨⟨b,(eq b).mp hb,fun d hd => m.injective (((eq d).mpr hd).trans hb.symm)⟩,?_⟩
  intro t ht
  have ht' := (eq t).mpr ht
  exact ⟨m.lt_iff_lt.mp (ht' ▸ a : scaled x n r l < scaled x n r t),
    m.lt_iff_lt.mp (by rw [ht']; exact c)⟩

def value (x y : ℕ → ℝ) (n : ℕ) (a b : ℝ) :=
  ∑ i ∈ range n, (y i*(a+b*x i)-exp (a+b*x i))

def fit (x y : ℕ → ℝ) (n : ℕ) (a b : ℝ) :=
  (∑ i ∈ range n, y i) = ∑ i ∈ range n, exp (a+b*x i) ∧
  (∑ i ∈ range n, x i*y i) = ∑ i ∈ range n, x i*exp (a+b*x i)

/-- The tangent bound applies also to noninteger responses. -/
theorem maximum {x y : ℕ → ℝ} {n : ℕ} {a b : ℝ}
    (h : fit x y n a b) (c d : ℝ) : value x y n c d ≤ value x y n a b := by
  have z : (∑ i ∈ range n, ((c-a)*(y i-exp (a+b*x i))+
      (d-b)*(x i*y i-x i*exp (a+b*x i)))) = 0 := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,h.1,h.2]
    ring
  unfold value
  rw [← add_zero (∑ i ∈ range n, (y i*(a+b*x i)-exp (a+b*x i))),← z,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp (c+d*x i-(a+b*x i))) (exp_pos (a+b*x i)).le
  rw [← exp_add,sub_add_cancel] at e
  linarith

def ybar (y : ℕ → ℝ) (n : ℕ) := (∑ i ∈ range n, y i)/n
def center (x y : ℕ → ℝ) (n : ℕ) := ybar (fun i => x i*y i) n / ybar y n

theorem profile {x y : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hy : 0 < ybar y n)
    (a b : ℝ) : fit x y n a b ↔
    a = log (ybar y n/mass x n b) ∧ gap x n (center x y n) b = 0 := by
  have pos : 0 < mass x n b :=
    div_pos (sum_pos (fun _ _ => exp_pos _) (nonempty_range_iff.mpr hn.ne')) (by positivity)
  have ne : (n:ℝ) ≠ 0 := by positivity
  have eq : fit x y n a b ↔ ybar y n = exp a*mass x n b ∧
      ybar (fun i => x i*y i) n = exp a*first x n b := by
    simp only [fit,exp_add,ybar,mass,first,← mul_div_assoc,div_left_inj₀ ne,mul_sum]
    simp_rw [mul_left_comm (x _) (exp a)]
  rw [eq,← exp_eq_exp (x:=a),exp_log (div_pos hy pos),eq_div_iff pos.ne',eq_comm (a:=exp a * mass x n b),
    and_congr_right_iff]
  intro h
  rw [gap,sub_eq_zero,center,div_mul_eq_mul_div,eq_div_iff hy.ne',h]
  constructor <;> intro e
  · rw [e]; ring
  · apply mul_right_cancel₀ pos.ne'
    rw [← e]
    ring

end
end TopicsSampling.Count
