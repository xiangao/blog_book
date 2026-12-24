import TopicsLean.Bridge

namespace TopicsLean.Proxies
open Finset

/-- Two worlds with V and Z independent fair coins, assignment A=V,
    U and W constant. The first response is a, the second is V.
    The equality of conditional totals checks exposure proxy independence
    for either schedule, for every action and both levels of Z. -/
theorem selection :
    let first := fun (a : Bool) (_ : Bool) => if a then (1:ℝ) else 0
    let second := fun (_ : Bool) (v : Bool) => if v then (1:ℝ) else 0
    let mean := fun f : Bool → ℝ => (f false + f true)/2
    (∀ v, first v v = second v v) ∧
    (∀ f ∈ ({first,second} : Set (Bool → Bool → ℝ)), ∀ a z y : Bool,
      (∑ v : Bool, ∑ j : Bool,
        if f a v = (if y then 1 else 0) ∧ j = z then (1:ℝ)/4 else 0) =
       (∑ v : Bool, if f a v = (if y then 1 else 0) then (1:ℝ)/2 else 0) * (1/2)) ∧
    mean (first true) = 1 ∧ mean (second true) = 1/2 ∧
    mean (first false) = 0 ∧ mean (second false) = 1/2 := by
  dsimp
  constructor
  · intro v; rfl
  constructor
  · intro f _ a z y
    cases z <;> simp [Fintype.sum_bool] <;> split_ifs <;> norm_num
  norm_num

/-- For a single proxy, the slope of U on A is the reverse regression
    coefficient. The coefficients in the structural treatment equation
    need not match it. V is the variance of U, S the error variance. -/
theorem reverseSlope (d V S : ℝ) (h : 0 < d^2*V+S) :
    d*V/(d^2*V+S) = d ↔ d*(V-(d^2*V+S)) = 0 := by
  rw [div_eq_iff h.ne']
  constructor <;> intro t <;> linarith

theorem adjust (b u w r k : ℝ) (known : u = r*w) :
    b+u*k - r*(w*k) = b := by rw [known]; ring

/-- Coordinates refer to five centered, pairwise orthogonal shocks
    with unit variance, in the order U, W error, Z error, A error,
    Y error. Their linear combinations have covariance equal to dot. -/
abbrev Loading := Fin 5 → ℝ
noncomputable def dot (x y : Loading) := ∑ i, x i*y i
noncomputable def latent : Loading := ![1,0,0,0,0]
noncomputable def proxyW : Loading := ![1/2,1,0,0,0]
noncomputable def proxyZ : Loading := ![1/2,0,1,0,0]
noncomputable def treatment : Loading := ![3/4,0,1/2,1,0]
noncomputable def outcome : Loading := ![7/8,0,1/4,1/2,1]

/-- Orthogonality and residual variance in the naive projection. -/
theorem naive :
    let a := treatment
    let w := proxyW
    let z := proxyZ
    let y := outcome
    let u := latent - (1/3:ℝ) • (w+z)
    let r := a - (1/6:ℝ) • w - (2/3:ℝ) • z
    dot u w = 0 ∧ dot u z = 0 ∧ dot u u = 2/3 ∧
    dot r w = 0 ∧ dot r z = 0 ∧ dot r r = 7/6 ∧ dot r a = 7/6 ∧
    dot r y/dot r a = 9/14 ∧ dot a y/dot a a = 1/2 + 6/29 := by
  norm_num [dot,latent,proxyW,proxyZ,treatment,outcome,Fin.sum_univ_succ]

/-- First stage and reduced form. A and Z are linearly independent.
    The fitted W has a nonzero coefficient of Z. -/
theorem stages :
    let a := treatment
    let z := proxyZ
    let s := (1/6:ℝ) • a + (1/12:ℝ) • z
    let r := outcome - (1/2:ℝ) • a - s
    dot a a * dot z z - dot a z ^ 2 = 3/2 ∧
    dot (proxyW-s) a = 0 ∧ dot (proxyW-s) z = 0 ∧
    dot r a = 0 ∧ dot r z = 0 ∧ dot r r = 7/6 := by
  norm_num [dot,proxyW,proxyZ,treatment,outcome,Fin.sum_univ_succ]

/-- The representative of the treatment coefficient in the instrument
    span is L = 2A-3Z. Compare the two residual variances. Under Gaussian
    shocks the structural residual is independent of the instruments. -/
theorem scale :
    let a := treatment
    let z := proxyZ
    let l := (2:ℝ) • a - (3:ℝ) • z
    let s := (1/6:ℝ) • a + (1/12:ℝ) • z
    let e := outcome - (1/2:ℝ) • a - proxyW
    let r := outcome - (1/2:ℝ) • a - s
    dot l a = 1 ∧ dot l proxyW = 0 ∧ dot l s = 0 ∧ dot l l = 8 ∧
    dot e a = 0 ∧ dot e z = 0 ∧ dot e e = 2 ∧
    dot l l * dot e e = 16 ∧ dot l l * dot r r = 28/3 ∧
    dot r r / dot e e = 7/12 := by
  norm_num [dot,proxyW,proxyZ,treatment,outcome,Fin.sum_univ_succ]

end TopicsLean.Proxies
