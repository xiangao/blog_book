import Mathlib

namespace TopicsLean.FullMatch

/-- A point records a score in integer units and a nonnegative dual
    value. Multiplicity matters, including for equal scores. -/
abbrev Point := ℕ × ℕ
def distance (x y : Point) := (x.1 - y.1) + (y.1 - x.1)
def value (xs : List Point) := (xs.map Prod.snd).sum
def linked (x y : Point) := x.2 + y.2 ≤ distance x y
def charge (x : Point) (ys : List Point) := (ys.map (distance x)).sum

/-- A full matching subclass is one center and one or more members of
    the opposite arm. true means the center is treated. -/
structure Star where
  arm : Bool
  center : Point
  first : Point
  rest : List Point

def Star.side (s : Star) (b : Bool) :=
  if s.arm = b then [s.center] else (s.first :: s.rest)
def Star.cost (s : Star) := charge s.center (s.first :: s.rest)
def rows (F : List Star) (b : Bool) := F.flatMap (fun s => s.side b)
def cost (F : List Star) := (F.map Star.cost).sum

theorem flip (x y : Point) (h : linked x y) : linked y x := by
  unfold linked distance at *
  omega

theorem leaves (x : Point) (ys : List Point)
    (h : ∀ y ∈ ys, linked x y) : value ys ≤ charge x ys := by
  induction ys with
  | nil => exact le_refl 0
  | cons y ys ih =>
    have e : y.2 ≤ distance x y :=
      le_trans (Nat.le_add_left _ _) (h y (by simp))
    simpa [value,charge] using add_le_add e (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem starBound (s : Star)
    (h : ∀ x ∈ s.side true, ∀ y ∈ s.side false, linked x y) :
    value (s.side true) + value (s.side false) ≤ s.cost := by
  obtain ⟨b,x,y,ys⟩ := s
  cases b <;> simp only [Star.side,Star.cost,Bool.false_eq_true,Bool.true_eq_false,
    if_true,if_false,List.mem_singleton,forall_eq] at *
  · have e := flip _ _ (h y (by simp))
    have l := leaves x ys (fun z hz => flip _ _ (h z (List.mem_cons_of_mem _ hz)))
    unfold linked at e
    simp [value,charge] at l ⊢
    omega
  · have e := h y (by simp)
    have l := leaves x ys (fun z hz => h z (List.mem_cons_of_mem _ hz))
    unfold linked at e
    simp [value,charge] at l ⊢
    omega

/-- Summing feasible vertex values gives a lower bound even when
    different assignments have different numbers of subclasses. -/
theorem lower (F : List Star)
    (h : ∀ x ∈ rows F true, ∀ y ∈ rows F false, linked x y) :
    value (rows F true) + value (rows F false) ≤ cost F := by
  induction F with
  | nil => exact le_refl 0
  | cons s F ih =>
    have split (b) : rows (s::F) b = s.side b ++ rows F b := by simp [rows]
    simp only [split,List.mem_append] at h
    have one := starBound s (fun x hx y hy => h x (Or.inl hx) y (Or.inl hy))
    have more := ih (fun x hx y hy => h x (Or.inr hx) y (Or.inr hy))
    rw [split,split]
    simp only [value,List.map_append,List.sum_append,cost,List.map_cons,List.sum_cons] at *
    omega

def valid (F : List Star) : Bool :=
  (rows F true).all fun x => (rows F false).all fun y => decide (x.2 + y.2 ≤ distance x y)

def optimal (F : List Star) :=
  ∀ G : List Star, (∀ b, (rows G b).Perm (rows F b)) → cost F ≤ cost G

theorem certificate (F : List Star) (ok : valid F)
    (tight : value (rows F true) + value (rows F false) = cost F) :
    optimal F := by
  intro G perm
  simp only [valid,List.all_eq_true,decide_eq_true_eq] at ok
  have e (b) : value (rows G b) = value (rows F b) :=
    ((perm b).map Prod.snd).sum_eq
  rw [← tight,← e,← e]
  exact lower G fun x hx y hy => ok x ((perm true).mem_iff.mp hx) y ((perm false).mem_iff.mp hy)

end TopicsLean.FullMatch
