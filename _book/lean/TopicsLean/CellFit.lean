import TopicsLean.Centering

namespace TopicsLean.CellFit
open Finset Interactions

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]

/-- Chapter 1. A row belongs to exactly one cell. A row weight can
    represent sampling mass, frequency or an observation weight. -/
def total (g : I → G) (w : I → ℝ) (c : G) :=
  ∑ i, if g i = c then w i else 0

noncomputable def avg (g : I → G) (w y : I → ℝ) (c : G) :=
  total g (fun i => w i * y i) c / total g w c

def risk (g : I → G) (w y : I → ℝ) (m : G → ℝ) :=
  ∑ i, w i * (y i - m (g i))^2

theorem partition (g : I → G) (v : I → ℝ) (d : G → ℝ) :
    (∑ i, v i * d (g i)) = ∑ c, total g v c * d c := by
  simp only [total,sum_mul]
  rw [sum_comm (s := (univ : Finset G))]
  simp [ite_mul]

omit [Fintype G] in
theorem nonnegative (g : I → G) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (c : G) :
    0 ≤ total g w c := by
  apply sum_nonneg
  intro i _
  split <;> simp [hw]

omit [Fintype G] in
theorem positive (g : I → G) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (c : G) :
    0 < total g w c ↔ ∃ i, g i = c ∧ 0 < w i := by
  constructor
  · intro h
    by_contra! hz
    apply (not_le_of_gt h)
    apply sum_nonpos
    intro i _
    split
    · exact hz i ‹_›
    · exact le_rfl
  · rintro ⟨i,hi,wi⟩
    unfold total
    refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ i,?_⟩
    · split <;> simp [hw]
    · simpa [hi] using wi

omit [Fintype G] in
theorem score (g : I → G) (w y : I → ℝ) (hw : ∀ i, 0 ≤ w i) (c : G) :
    total g (fun i => w i * (y i - avg g w y (g i))) c = 0 := by
  have move : total g (fun i => w i * (y i - avg g w y (g i))) c =
      total g (fun i => w i * y i) c - total g w c * avg g w y c := by
    unfold total
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : g i = c <;> simp [hi,mul_sub]
  rw [move]
  by_cases h : 0 < total g w c
  · rw [avg, mul_div_cancel₀ _ h.ne',sub_self]
  · rw [positive g w hw] at h
    push_neg at h
    have hz : ∀ i, g i = c → w i = 0 := fun i hi => le_antisymm (h i hi) (hw i)
    have drop (v : I → ℝ) : total g (fun i => w i * v i) c = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases hi : g i = c <;> simp [hi, hz]
    rw [drop y, show total g w c = 0 from by simpa using drop (fun _ => 1)]
    ring

/-- The full loss gap is a weighted squared distance on supported cells.
    No value is claimed for a conditional mean off support. -/
theorem decomposition (g : I → G) (w y : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (m : G → ℝ) :
    risk g w y m = risk g w y (avg g w y) +
      ∑ c, total g w c * (m c - avg g w y c)^2 := by
  let d := fun c => m c - avg g w y c
  have cross : ∑ i, w i*(y i - avg g w y (g i))*d (g i) = 0 := by
    rw [partition g (fun i => w i*(y i - avg g w y (g i))) d]
    simp [score g w y hw]
  rw [← partition g w (fun c => d c ^ 2)]
  calc
    _ = risk g w y (avg g w y) + (∑ i, w i * d (g i)^2) -
          2 * (∑ i, w i*(y i - avg g w y (g i))*d (g i)) := by
      unfold risk
      rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      dsimp [d]
      ring
    _ = _ := by rw [cross,mul_zero,sub_zero]

theorem optimal (g : I → G) (w y : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (m : G → ℝ) :
    (∀ t, risk g w y m ≤ risk g w y t) ↔
    ∀ c, 0 < total g w c → m c = avg g w y c := by
  have nn (v : G → ℝ) (c : G) :
      0 ≤ total g w c * (v c - avg g w y c)^2 :=
    mul_nonneg (nonnegative g w hw c) (sq_nonneg _)
  constructor
  · intro h c hc
    have hv := h (avg g w y)
    rw [decomposition g w y hw m] at hv
    have hi := single_le_sum (s := univ)
      (f := fun j => total g w j * (m j - avg g w y j)^2)
      (fun j _ => nn m j) (mem_univ c)
    by_contra he
    have := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
    exact (not_lt_of_ge hv) (lt_add_of_pos_right _ (lt_of_lt_of_le this hi))
  · intro h t
    rw [decomposition g w y hw m,decomposition g w y hw t]
    apply add_le_add_left
    apply sum_le_sum
    intro c _
    have e : total g w c * (m c - avg g w y c)^2 = 0 := by
      rcases (nonnegative g w hw c).eq_or_lt with hz | hp
      · rw [← hz,zero_mul]
      · simp [h c hp]
    rw [e]
    exact nn t c

/-- Saturated binary regression. -/
abbrev Cell := Bool × Bool

def bit (b : Bool) : ℝ := if b then 1 else 0

def table (a b c d : ℝ) (k : Cell) := index a b c d (bit k.1) (bit k.2)

def gap (m : Cell → ℝ) :=
  (m (true,true) - m (true,false)) - (m (false,true) - m (false,false))

theorem coefficients (m : Cell → ℝ) :
    table (m (false,false)) (m (true,false)-m (false,false))
        (m (false,true)-m (false,false)) (gap m) = m := by
  funext ⟨i,j⟩
  cases i <;> cases j <;> simp [table,index,bit,gap]

theorem interaction (a b c d : ℝ) : gap (table a b c d) = d := by
  simp [gap,table,index,bit]
  ring

/-- No rank condition imposed. This statement compares the actual
    unweighted four-parameter objective with every possible competitor. -/
theorem regression (g : I → Cell) (y : I → ℝ) (a b c d : ℝ) :
    Centering.minimizes (fun i => bit (g i).1) (fun i => bit (g i).2) y a b c d ↔
    ∀ k, (∃ i, g i = k) → table a b c d k = avg g (fun _ => 1) y k := by
  have cmp (u v w s : ℝ) : Centering.loss (fun i => bit (g i).1)
      (fun i => bit (g i).2) y u v w s = risk g (fun _ => 1) y (table u v w s) := by
    simp [Centering.loss, risk,table]
  have h := optimal g (fun _ => 1) y (fun _ => zero_le_one) (table a b c d)
  simp only [positive g (fun _ => 1) (fun _ => zero_le_one),zero_lt_one,and_true] at h
  rw [← h]
  unfold Centering.minimizes
  simp_rw [cmp]
  constructor
  · intro fit m
    simpa only [coefficients] using fit (m (false,false)) (m (true,false)-m (false,false))
      (m (false,true)-m (false,false)) (gap m)
  · exact fun fit u v w s => fit (table u v w s)

theorem identified (g : I → Cell) (y : I → ℝ) (a b c d : ℝ)
    (full : Function.Surjective g)
    (fit : Centering.minimizes (fun i => bit (g i).1) (fun i => bit (g i).2) y a b c d) :
    d = gap (avg g (fun _ => 1) y) := by
  have hm := funext fun k => (regression g y a b c d).mp fit k (full k)
  rw [← hm,interaction]

theorem missing (g : I → Cell) (y : I → ℝ) (k : Cell)
    (empty : ∀ i, g i ≠ k) (d : ℝ) :
    ∃ a b c, Centering.minimizes (fun i => bit (g i).1) (fun i => bit (g i).2) y a b c d := by
  let m := avg g (fun _ => 1) y
  let shift := if k.1 = k.2 then d-gap m else gap m-d
  let r := fun j => if j = k then m j + shift else m j
  have hg : gap r = d := by
    unfold r shift
    rcases k with ⟨u,v⟩
    cases u <;> cases v <;> simp [gap] <;> ring
  refine ⟨r (false,false), r (true,false)-r (false,false), r (false,true)-r (false,false), ?_⟩
  rw [← hg,regression,coefficients]
  rintro j ⟨i,rfl⟩
  exact if_neg (empty i)

end TopicsLean.CellFit
