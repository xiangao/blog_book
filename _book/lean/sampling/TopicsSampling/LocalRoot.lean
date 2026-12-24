module
public import TopicsSampling.Row
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
open Filter Metric
open scoped Topology NNReal
namespace TopicsSampling.Root
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Local existence by iterating the score step preconditioned by the
    inverse population derivative. The fitted sample need not be regular
    outside the ball. -/
theorem localRoot (g : E → E) (A : E → E → E →L[ℝ] E)
    (J : (E →L[ℝ] E)ˣ) (b : E) (r : ℝ) (hr : 0 < r)
    (eq : ∀ a c, A a c (c-a) = g c - g a)
    (atb : ‖(J.inv : E →L[ℝ] E) (g b)‖ ≤ r/2)
    (near : ∀ a ∈ closedBall b r, ∀ c ∈ closedBall b r,
      ‖J.inv‖ * ‖A a c - J.val‖ ≤ 1/2) :
    ∃ y ∈ closedBall b r, g y = 0 := by
  let T := fun a => a - J.inv (g a)
  have hT (a) (ha : a ∈ closedBall b r) (c) (hc : c ∈ closedBall b r) :
      dist (T c) (T a) ≤ (1/2:ℝ) * dist c a := by
    have step : T c - T a = -(J.inv ((A a c - J.val) (c-a))) := by
      rw [sub_apply,eq,map_sub,← mul_apply_eq_comp,J.inv_val,
        one_apply_eq_self,map_sub]
      unfold T
      abel
    rw [dist_eq_norm,dist_eq_norm,step,norm_neg]
    exact (J.inv.le_opNorm _).trans <| (mul_le_mul_of_nonneg_left
      ((A a c - J.val).le_opNorm _) (norm_nonneg _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (near a ha c hc) (norm_nonneg _))
  have hb := mem_closedBall_self hr.le (x := b)
  have maps : Set.MapsTo T (closedBall b r) (closedBall b r) := by
    intro a ha
    have hd : dist (T b) b ≤ r/2 := by
      simpa [T,dist_eq_norm] using atb
    apply mem_closedBall.mpr
    linarith [dist_triangle (T a) (T b) b,hT b hb a ha,mem_closedBall.mp ha]
  have ctr : ContractingWith (1/2 : ℝ≥0) (maps.restrict T _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun a c => ?_⟩
    simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact hT c.1 c.2 a.1 a.2
  obtain ⟨y,hy,fix,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps ctr hb (edist_ne_top _ _)
  refine ⟨y,hy,?_⟩
  have zero : J.inv (g y) = 0 := sub_eq_self.mp fix.eq
  simpa only [← mul_apply_eq_comp,J.val_inv,one_apply_eq_self,map_zero]
    using congrArg J.val zero

/-- Score convergence, convergence of curvature at the truth, and a
    bounded Lipschitz envelope imply eventual existence in every ball. -/
theorem nearby (g : ℕ → E → E) (A : ℕ → E → E → E →L[ℝ] E)
    (J : (E →L[ℝ] E)ˣ) (b : E) (L : ℕ → ℝ) (l : ℝ)
    (eq : ∀ n a c, A n a c (c-a) = g n c - g n a)
    (bound : ∀ n a c, ‖A n a c - A n b b‖ ≤ L n * (‖a-b‖ + ‖c-b‖))
    (pos : ∀ n, 0 ≤ L n)
    (G : Tendsto (fun n => g n b) atTop (𝓝 0))
    (H : Tendsto (fun n => A n b b) atTop (𝓝 J.val))
    (B : Tendsto L atTop (𝓝 l)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ y, dist y b < ε ∧ g n y = 0 := by
  intro ε he
  have limit : Tendsto (fun r : ℝ => ‖J.inv‖ * (l * (r+r))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => ‖J.inv‖ * (l * (r+r))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have he' : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ε := (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,small,rε⟩ := (hp.and
    ((limit.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)).and he')).exists
  have hg : Tendsto (fun n => ‖J.inv (g n b)‖) atTop (𝓝 0) := by
    simpa using ((J.inv.continuous.tendsto 0).comp G).norm
  have ht := (((B.mul_const (r+r)).add (H.sub_const J.val).norm).const_mul ‖J.inv‖)
  simp only [sub_self,norm_zero,add_zero] at ht
  filter_upwards [hg.eventually_lt_const (half_pos hr), ht.eventually_lt_const small]
    with n gn hn
  have close (a) (ha : a ∈ closedBall b r) (c) (hc : c ∈ closedBall b r) :
      ‖J.inv‖ * ‖A n a c - J.val‖ ≤ 1/2 := by
    apply le_trans _ hn.le
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (A n b b) _).trans
    exact add_le_add_left ((bound n a c).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mem_closedBall_iff_norm.mp ha) (mem_closedBall_iff_norm.mp hc)) (pos n))) _
  obtain ⟨y,hy,root⟩ := localRoot (g n) (A n) J b r hr (eq n) gn.le close
  exact ⟨y,(mem_closedBall.mp hy).trans_lt rε,root⟩

end TopicsSampling.Root
