import TopicsLean.Paths

namespace TopicsLean.Worlds

/-- Randomize treatment independently of two fair bits. The untreated
    mediator equals the first, the treated mediator the second. A third
    model (none) has the same observed law and obeys the cross-world
    assumption, using the third independent bit as response type. -/
def mediator (a u v : Bool) := if a then v else u

def response (mode : Option Bool) (a m v w : Bool) : Bool :=
  if a then false else m == (match mode with
    | none => w
    | some flip => xor v flip)

noncomputable def mass (F : Bool → Bool → Bool → Prop) : ℝ := by
  classical
  exact (∑ u : Bool, ∑ v : Bool, ∑ w : Bool, if F u v w then (1:ℝ) else 0)/8

noncomputable def joint (mode : Option Bool) (a s m k y : Bool) : ℝ :=
  mass fun u v w => mediator s u v = k ∧ response mode a m v w = y

noncomputable def margin (mode : Option Bool) (a m y : Bool) : ℝ :=
  mass fun _ v w => response mode a m v w = y

noncomputable def nested (mode : Option Bool) (a s : Bool) : ℝ :=
  mass fun u v w => response mode a (mediator s u v) v w = true

theorem overlap (a k : Bool) :
    (mass fun u v _ => mediator a u v = k) = 1/2 := by
  cases a <;> cases k <;> norm_num [mass,mediator,Fintype.sum_bool]

theorem sameArm (mode : Option Bool) (a m k y : Bool) :
    joint mode a a m k y = (1/2)*margin mode a m y ∧
    margin mode a m y = (if a then (if y then 0 else 1) else 1/2) := by
  rcases mode with _|(_|_) <;> cases a <;> cases m <;> cases k <;> cases y <;>
    simp only [joint,margin,mass,Fintype.sum_bool] <;> norm_num [mediator,response]

theorem observed (mode : Option Bool) (a m y : Bool) :
    (mass fun u v w => mediator a u v = m ∧
      response mode a (mediator a u v) v w = y) =
    (if a then (if y then 0 else 1/2) else 1/4) := by
  have eq : (fun u v w => mediator a u v = m ∧
      response mode a (mediator a u v) v w = y) =
      (fun u v w => mediator a u v = m ∧ response mode a m v w = y) := by
    funext u v w
    by_cases h : mediator a u v = m <;> simp [h]
  rw [eq]
  change joint mode a a m m y = _
  rw [(sameArm mode a m m y).1,(sameArm mode a m m y).2]
  cases a <;> cases y <;> norm_num

theorem coupling (a s m k y : Bool) :
    joint none a s m k y = (1/2)*margin none a m y := by
  cases a <;> cases s <;> cases m <;> cases k <;> cases y <;>
    simp only [joint,margin,mass,Fintype.sum_bool] <;> norm_num [mediator,response]

theorem unidentified :
    nested (some false) false true = 1 ∧ nested (some true) false true = 0 ∧
    nested none false true = 1/2 := by
  simp only [nested,mass,Fintype.sum_bool]
  norm_num [mediator,response]

end TopicsLean.Worlds
