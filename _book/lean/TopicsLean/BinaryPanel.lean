import TopicsLean.BinaryControl
import TopicsLean.Counts

namespace TopicsLean.Control
open Real Finset
noncomputable section

/-- Cell coordinates are (instrument,treatment). Use both instrument
    levels in each unit, with 60 observations at each level. -/
abbrev Cell := Bool × Bool
def dval (i : Cell) : ℝ := if i.2 then 1 else 0
def freq (i : Cell) := if i.2 then take i.1 else 60-take i.1
def mult (i : Cell) := if i.2 then chosen i.1 else other i.1
def pred (a b r : ℝ) (i : Cell) := a + b*dval i + r*(dval i-prop i.1)
def correct (c b : ℝ) := pred (c+11/15*log 2) b (4*log 2)
def totalY (c b : ℝ) (i : Cell) := exp (c+b*dval i)*mult i

theorem positiveCount (i : Cell) : 0 < freq i := by
  rcases i with ⟨z,d⟩
  cases z <;> cases d <;> norm_num [freq,take]

theorem cellTotal (c b : ℝ) (i : Cell) :
    totalY c b i = freq i*exp (correct c b i) := by
  have eq : mult i/freq i = factor (dval i) i.1 := by
    rcases i with ⟨z,d⟩
    cases d
    · exact (exactResidual z).2
    exact (exactResidual z).1
  have h := (div_eq_iff (positiveCount i).ne').mp eq
  rw [totalY,h,factor,← mul_assoc,← exp_add,correct,pred,mul_comm]
  congr 2
  ring

theorem identified (a b r k t h : ℝ)
    (e : ∀ i, pred a b r i = pred k t h i) : b = t ∧ r = h ∧ a = k := by
  have e1 := e (false,false)
  have e2 := e (false,true)
  have e3 := e (true,false)
  norm_num [pred,dval,prop,take] at e1 e2 e3
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Exact within-unit first-stage loss around its fitted cell mean. -/
theorem firstLoss (z : Bool) (u : ℝ) :
    let L := fun t => take z*(1-t)^2+(60-take z)*t^2
    L u = L (prop z)+60*(u-prop z)^2 := by
  unfold prop
  ring

variable {I : Type*} [Fintype I] [Nonempty I]
def criterion (c : I → ℝ) (b : ℝ) (a : I → ℝ) (t r : ℝ) :=
  ∑ j, ∑ i : Cell, (totalY (c j) b i * pred (a j) t r i -
    freq i*exp (pred (a j) t r i))

omit [Nonempty I] in
theorem optimum (c : I → ℝ) (b : ℝ) (a : I → ℝ) (t r : ℝ) :
    criterion c b a t r ≤
      criterion c b (fun j => c j + 11/15*log 2) b (4*log 2) := by
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  change _ ≤ totalY (c j) b i * correct (c j) b i - freq i*exp (correct (c j) b i)
  by_cases e : pred (a j) t r i = correct (c j) b i
  · rw [e]
  rw [cellTotal]
  have z := mul_lt_mul_of_pos_left (Counts.poissonTarget _ _ e) (positiveCount i)
  linarith

/-- Repeat the same type counts with a separate outcome intercept
    for every unit. Every alternative slope strictly lowers the
    sample criterion. All four cell totals are integers, for example,
    at c = log 30 and b = log 2. -/
theorem exactFit (c : I → ℝ) (b : ℝ) (a : I → ℝ) (t r : ℝ) (ne : t ≠ b) :
    criterion c b a t r <
      criterion c b (fun j => c j + 11/15*log 2) b (4*log 2) := by
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro j _
  have one (i) (hi : pred (a j) t r i ≠ correct (c j) b i) :
      totalY (c j) b i * pred (a j) t r i - freq i*exp (pred (a j) t r i) <
      totalY (c j) b i * correct (c j) b i - freq i*exp (correct (c j) b i) := by
    rw [cellTotal]
    have z := mul_lt_mul_of_pos_left (Counts.poissonTarget _ _ hi) (positiveCount i)
    linarith
  have bad : ∃ i, pred (a j) t r i ≠ correct (c j) b i := by
    by_contra! h
    exact ne (identified (a j) t r (c j+11/15*log 2) b (4*log 2) h).1
  obtain ⟨i,hi⟩ := bad
  refine sum_lt_sum (fun k _ => ?_) ⟨i,mem_univ _,one i hi⟩
  by_cases e : pred (a j) t r k = correct (c j) b k
  · rw [e]; exact le_rfl
  exact (one k e).le

end
end TopicsLean.Control
