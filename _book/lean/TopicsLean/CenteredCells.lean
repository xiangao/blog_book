import TopicsLean.CellFit

namespace TopicsLean.CenteredCells
open Finset CellFit

variable {S I : Type*} [Fintype S]

/-- All centered dummies are allowed. One can drop a redundant dummy
    without changing the set of response tables. -/
def table (q : S → ℝ) (a b : ℝ) (u v : S → ℝ) (c : S × Bool) :=
  a + (u c.1 - ∑ s, q s*u s) + if c.2 then b + (v c.1 - ∑ s, q s*v s) else 0

def target (q : S → ℝ) (m : S × Bool → ℝ) :=
  ∑ s, q s*(m (s,true) - m (s,false))

theorem onto (q : S → ℝ) (m : S × Bool → ℝ) :
    ∃ a b u v, table q a b u v = m := by
  refine ⟨∑ s, q s*m (s,false),target q m,fun s => m (s,false),
    fun s => m (s,true)-m (s,false),?_⟩
  funext c
  rcases c with ⟨s,t⟩
  cases t <;> simp [table,target]

theorem effect (q : S → ℝ) (mass : ∑ s, q s = 1) (a b : ℝ) (u v : S → ℝ) :
    target q (table q a b u v) = b := by
  simp only [target,table,if_true,Bool.false_eq_true,if_false,add_zero,add_sub_cancel_left,
    mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,mass,one_mul,sub_self]

variable [DecidableEq S] [Fintype I]

theorem centered (g : I → S × Bool) (y : I → ℝ) (q : S → ℝ) (mass : ∑ s, q s = 1)
    (support : ∀ c, 0 < total g (fun _ => 1) c)
    (a b : ℝ) (u v : S → ℝ)
    (fit : ∀ A B U V, risk g (fun _ => 1) y (table q a b u v) ≤
      risk g (fun _ => 1) y (table q A B U V)) :
    b = target q (avg g (fun _ => 1) y) := by
  have eq : table q a b u v = avg g (fun _ => 1) y := by
    have h : ∀ m, risk g (fun _ => 1) y (table q a b u v) ≤ risk g (fun _ => 1) y m := by
      intro m
      obtain ⟨A,B,U,V,rfl⟩ := onto q m
      exact fit A B U V
    exact funext fun c => (optimal _ _ _ (by simp) _).mp h c (support c)
  rw [← eq,effect _ mass]

/-- If a positive-mass cell is missing, the centered coefficient can
    differ across equally good fits. We vary a missing treated cell. -/
theorem missingTreated (g : I → S × Bool) (y : I → ℝ) (q : S → ℝ) (s : S)
    (miss : ∀ i, g i ≠ (s,true)) (pos : 0 < q s) :
    ∃ m n, (∀ t, risk g (fun _ => 1) y m ≤ risk g (fun _ => 1) y t) ∧
      (∀ t, risk g (fun _ => 1) y n ≤ risk g (fun _ => 1) y t) ∧ target q m ≠ target q n := by
  let m := avg g (fun _ => 1) y
  let n := fun c => m c + if c = (s,true) then 1 else 0
  have best : ∀ t, risk g (fun _ => 1) y m ≤ risk g (fun _ => 1) y t :=
    (optimal _ _ _ (by simp) _).mpr (fun _ _ => rfl)
  have eq : risk g (fun _ => 1) y n = risk g (fun _ => 1) y m := by
    simp [risk,n,miss]
  refine ⟨m,n,best,fun t => eq.trans_le (best t),?_⟩
  have shift : target q n - target q m = q s := by
    unfold target
    rw [← sum_sub_distrib,sum_eq_single s]
    · simp [n]; ring
    · intro j _ hj
      simp [n,hj]
    · simp
  linarith

end TopicsLean.CenteredCells
