module
public import TopicsSampling.DesignTea

@[expose] public section
open Matrix Finset
namespace TopicsSampling.Design
noncomputable section

/-- The 18 selected profiles in alphabetical factor order, indexed from zero. -/
def selected : List Tea := [(0,0,0,1),(1,1,0,1),(1,2,0,1),(2,0,1,1),(0,1,1,1),(2,2,1,1),
  (1,0,2,1),(0,1,2,1),(2,2,2,1),(2,0,0,0),(2,1,0,0),(0,2,0,0),
  (1,0,1,0),(1,1,1,0),(0,2,1,0),(0,0,2,0),(2,1,2,0),(1,2,2,0)]

def allTea : List Tea := (List.range 54).map fun n =>
  (⟨n%3,by omega⟩,⟨n/3%3,by omega⟩,⟨n/9%3,by omega⟩,⟨n/27%2,by omega⟩)

theorem covers : ∀ x : Tea, x ∈ allTea := by decide +kernel

theorem sizes : allTea.length = 54 ∧ selected.length = 18 ∧ selected.Nodup ∧ allTea.Nodup := by
  decide +kernel

def ic (i : Fin 3) : ℤ := ![-1,1,0] i
def idd (i : Fin 3) : ℤ := ![-1,-1,2] i
def ie (i : Fin 2) : ℤ := ![-1,1] i
def ir (x : Tea) : Fin 8 → ℤ :=
  ![1,ic x.1,idd x.1,ic x.2.1,idd x.2.1,ic x.2.2.1,idd x.2.2.1,ie x.2.2.2]

theorem cast (x : Tea) (i : Fin 8) : (ir x i : ℝ) = row x i := by
  have hc (j : Fin 3) : (ic j : ℝ) = c j := by fin_cases j <;> norm_num [ic,c]
  have hd (j : Fin 3) : (idd j : ℝ) = d j := by fin_cases j <;> norm_num [idd,d]
  have he (j : Fin 2) : (ie j : ℝ) = e j := by fin_cases j <;> norm_num [ie,e]
  fin_cases i <;> simp [ir,row,hc,hd,he]

def gram (xs : List Tea) (i j : Fin 8) : ℤ :=
  (xs.map (fun x => ir x i*ir x j)).sum

def totals : Fin 8 → ℤ := ![18,12,36,12,36,12,36,18]

set_option maxHeartbeats 2000000 in
theorem certificate : ∀ i j, gram selected i j = (if i=j then totals i else 0) ∧
    gram allTea i j = 3*gram selected i j := by decide +kernel

theorem lift (xs : List Tea) (i j : Fin 8) :
    (xs.map (fun x => row x i*row x j)).sum = (gram xs i j:ℝ) := by
  unfold gram
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,cast]

theorem matrices (i j : Fin 8) :
    (selected.map (fun x => row x i*row x j)).sum = 18 * full i j ∧
    (allTea.map (fun x => row x i*row x j)).sum = 54 * full i j := by
  have hm : (totals i : ℝ) = 18 * diagTea i := by fin_cases i <;> norm_num [totals,diagTea]
  rw [lift,lift,(certificate i j).2,(certificate i j).1]
  by_cases h : i = j <;> simp [full,h]
  subst j
  rw [hm]
  constructor <;> ring

end
end TopicsSampling.Design
