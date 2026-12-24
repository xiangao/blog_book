module
public import TopicsSampling.TiltGradient

@[expose] public section
open Finset
namespace TopicsSampling.Mediator
noncomputable section

/-- Fix w,z,m and two arms a,b. Store unnormalized moments, so each
    coordinate is linear along a mixture path of the observed law.
    f=P(w), a=P(w,a), b=P(w,b), z=P(w,a,z), m=P(w,b,m),
    u=P(w,a,z,m), y=E[Y 1(w,a,z,m)]. -/
structure Cell where
  f : ℝ
  a : ℝ
  b : ℝ
  z : ℝ
  m : ℝ
  u : ℝ
  y : ℝ

def value (c : Cell) := c.f*(c.z/c.a)*(c.m/c.b)*(c.y/c.u)

def score (c t : Cell) :=
  let p := c.z/c.a
  let r := c.m/c.b
  let q := c.y/c.u
  t.f*p*r*q + c.f/c.a*(t.z-p*t.a)*r*q +
    c.f/c.b*(t.m-r*t.b)*p*q + c.f*p*r/c.u*(t.y-q*t.u)

def support (c : Cell) := c.a ≠ 0 ∧ c.b ≠ 0 ∧ c.u ≠ 0

def path (c t : Cell) (x : ℝ) : Cell :=
  ⟨c.f+x*t.f,c.a+x*t.a,c.b+x*t.b,c.z+x*t.z,c.m+x*t.m,c.u+x*t.u,c.y+x*t.y⟩

theorem ratio (z a dz da : ℝ) (h : a ≠ 0) :
    HasDerivAt (fun x : ℝ => (z+x*dz)/(a+x*da)) ((dz-(z/a)*da)/a) 0 := by
  have k := (((hasDerivAt_id' (0:ℝ)).mul_const dz).const_add z).div
    (((hasDerivAt_id' (0:ℝ)).mul_const da).const_add a) (by simpa using h)
  convert k using 1
  simp
  field_simp

theorem derivative {c : Cell} (t : Cell) (h : support c) :
    HasDerivAt (fun x => value (path c t x)) (score c t) 0 := by
  have a := ((hasDerivAt_id' (0:ℝ)).mul_const t.f).const_add c.f
  have v := ((a.mul (ratio c.z _ t.z t.a h.1)).mul
    (ratio c.m _ t.m t.b h.2.1)).mul (ratio c.y _ t.y t.u h.2.2)
  convert v using 1
  · rfl
  simp [score]
  ring

theorem centered {c : Cell} (h : support c) : score c c = value c := by
  simp [score,value,div_mul_cancel₀ _ h.1,div_mul_cancel₀ _ h.2.1,div_mul_cancel₀ _ h.2.2]

variable {I J : Type*} [Fintype I] [Fintype J]

def mix (w : I → ℝ) (r : I → Cell) : Cell :=
  ⟨∑ i, w i*(r i).f,∑ i, w i*(r i).a,∑ i, w i*(r i).b,
    ∑ i, w i*(r i).z,∑ i, w i*(r i).m,∑ i, w i*(r i).u,∑ i, w i*(r i).y⟩

theorem linear (c : Cell) (w : I → ℝ) (r : I → Cell) :
    score c (mix w r) = ∑ i, w i*score c (r i) := by
  simp only [score,mix,sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Index j ranges over all triples (w,z,m). With direction w_i=p_i S_i
    this is the pairing with the centered influence function. -/
theorem represent (p w : I → ℝ) (r : J → I → Cell) (h : ∀ j, support (mix p (r j)))
    (z : ∑ i, w i = 0) :
    HasDerivAt (fun x => ∑ j, value (path (mix p (r j)) (mix w (r j)) x))
      (∑ i, w i * (∑ j, (score (mix p (r j)) (r j i) - value (mix p (r j))))) 0 := by
  simp only [mul_sum,mul_sub,sum_sub_distrib]
  rw [sum_comm,sum_comm (f:=fun i j => w i * value (mix p (r j)))]
  simp_rw [← sum_mul,z,zero_mul,sum_const_zero,sub_zero]
  simp_rw [← linear]
  exact HasDerivAt.fun_sum fun j _ => derivative _ (h j)

/-- Bayes' rule. g,h are treatment probabilities given W and given
    (M,W). r conditions the intermediate confounder on M as well.
    The two joint factorizations recover the desired mediator ratio. -/
theorem bayes (g b h l p r k t m : ℝ)
    (a : g*p*k = h*r*m) (c : b*t = l*m) (bg : b ≠ 0)
    (hh : h ≠ 0) (rr : r ≠ 0) (kk : k ≠ 0) :
    g/b*(p/r)*(l/h) = t/k := by
  field_simp
  linear_combination l*a - h*r*c

theorem binary (z p u v : ℝ) (h : z = 0 ∨ z = 1) :
    (if z = 1 then u else v) - (p*u+(1-p)*v) = (u-v)*(z-p) := by
  rcases h with rfl | rfl <;> norm_num <;> ring

end
end TopicsSampling.Mediator
