import TopicsLean.FirthRoots

namespace TopicsLean.Firth
open Real Logit Finset BernoulliFit
noncomputable section

/-- Eight observations at zero, one at each endpoint. Every response
    is zero. Reflecting the predictor interchanges the endpoints. -/
def sample : Bool ⊕ Fin 8 → ℝ := Sum.elim (fun i => if i then 1 else -1) (fun _ => 0)

theorem spread : ∃ i j, sample i ≠ sample j :=
  ⟨Sum.inl true,Sum.inl false,by norm_num [sample]⟩

def w (p : ℝ) := p*(1-p)
def quality (l m r : ℝ) :=
  (8*w m*(w l+w r)+4*w l*w r)*((1-l)*(1-m)^8*(1-r))^2

theorem criterion (a b : ℝ) : exp (2*fit sample 0 (a,b)) =
    quality (prob (a-b)) (prob a) (prob (a+b)) := by
  let z := design sample (a,b)
  have e : 2*fit sample 0 (a,b) = log (det sample z) + 2*(-objective 0 z) := by
    unfold fit penalized z
    ring
  have d : det sample z =
      8*w (prob a)*(w (prob (a-b))+w (prob (a+b)))+4*w (prob (a-b))*w (prob (a+b)) := by
    simp [det,z,design,line,Fintype.sum_sum_type,Fintype.sum_bool,sample,
      sub_eq_add_neg,density,w]
    ring
  have q : exp (-objective 0 z) =
      (1-prob (a-b))*(1-prob a)^8*(1-prob (a+b)) := by
    have hh (t : ℝ) : exp (-loss 0 t) = 1-prob t := by
      rw [likelihood]
      simpa using exp_log (sub_pos.mpr (LogOdds.interior t).2)
    rw [objective,← sum_neg_distrib,exp_sum]
    simp [hh,z,design,line,Fintype.prod_sum_type,Fintype.prod_bool,sample,sub_eq_add_neg]
    ring
  rw [e,exp_add,exp_log (rank sample z spread),d,two_mul (-objective _ _),exp_add,q]
  unfold quality
  ring

theorem reflection (a b : ℝ) : fit sample 0 (a,-b) = fit sample 0 (a,b) := by
  have e : exp (2*fit sample 0 (a,-b)) = exp (2*fit sample 0 (a,b)) := by
    rw [criterion,criterion,sub_neg_eq_add,← sub_eq_add_neg]
    unfold quality
    ring
  linarith [exp_injective e]

/-- Compare a rational-odds candidate to every possible maximum
    with slope zero. The strict comparison uses exact arithmetic. -/
theorem offAxis (a : ℝ) (opt : ∀ c, fit sample 0 c ≤ fit sample 0 (a,0)) : False := by
  have p := null sample a spread opt
  norm_num [Fintype.card_sum] at p
  have eq : prob a = 1/12 := by linarith
  have better : exp (2*fit sample 0 (a,0)) <
      exp (2*fit sample 0 (-log 13,log 3)) := by
    rw [criterion,criterion,sub_zero,add_zero,eq]
    have u : prob (-log 13 - log 3) = 1/40 := by
      rw [prob,neg_sub,sub_neg_eq_add,exp_add,exp_log (by norm_num),exp_log (by norm_num)]
      norm_num
    have v : prob (-log 13 + log 3) = 3/16 := by
      rw [prob,neg_add,neg_neg,← sub_eq_add_neg,exp_sub,exp_log (by norm_num),exp_log (by norm_num)]
      norm_num
    have m : prob (-log 13) = 1/14 := by norm_num [prob,exp_log]
    rw [u,v,m]
    norm_num [quality,w]
  linarith [exp_lt_exp.mp better,opt (-log 13,log 3)]

theorem multiple : ∃ a b : ℝ, b ≠ 0 ∧ (∀ c, fit sample 0 c ≤ fit sample 0 (a,b)) ∧
    ∀ c, fit sample 0 c ≤ fit sample 0 (a,-b) := by
  obtain ⟨⟨a,b⟩,h⟩ := attained sample 0 spread (fun _ => Or.inl rfl)
  refine ⟨a,b,?_,h,fun c => by rw [reflection]; exact h c⟩
  rintro rfl
  exact offAxis a h

end
end TopicsLean.Firth
