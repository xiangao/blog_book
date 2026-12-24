module
public import TopicsSampling.FoldVariance

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace TopicsSampling.Residual
open Fold
noncomputable section

def delta (n : ℕ) (z h : ℕ → ℝ) := avg n z / avg n h
def fit (n : ℕ) (z h : ℕ → ℝ) := fun i => z i - delta n z h * h i
def meat (n : ℕ) (z h : ℕ → ℝ) := sqAvg n (fit n z h)
def sc (v r : ℕ → ℝ) (t : ℝ) := fun i => v i*(r i-t*v i)
def slope (n : ℕ) (v r : ℕ → ℝ) := prodAvg n v r / sqAvg n v

theorem moment (n : ℕ) (v r : ℕ → ℝ) (t : ℝ) :
    avg n (sc v r t) = prodAvg n v r - t * sqAvg n v := by
  unfold sc prodAvg sqAvg avg
  rw [← mul_div_assoc,← sub_div,mul_sum,← sum_sub_distrib]
  exact congrArg (· / (n:ℝ)) (sum_congr rfl (fun _ _ => by ring))

theorem estimate (n : ℕ) (v r : ℕ → ℝ) (t : ℝ) (a : 0 < sqAvg n v) :
    slope n v r - t = delta n (sc v r t) (fun i => v i^2) := by
  rw [delta,moment,sub_div]
  change _ = _ - t * sqAvg n v / sqAvg n v
  rw [mul_div_cancel_right₀ _ a.ne']
  rfl

/-- Studentization cancels the estimated derivative. If the entire
    regressor is zero, both statistics use Lean's zero-division value. -/
theorem pivot (n : ℕ) (v r : ℕ → ℝ) (t : ℝ) :
    Real.sqrt n * (slope n v r - t) /
      (Real.sqrt (sqAvg n (sc v r (slope n v r))) / sqAvg n v) =
    Real.sqrt n * avg n (sc v r t) /
      Real.sqrt (meat n (sc v r t) (fun i => v i^2)) := by
  have a : 0 ≤ sqAvg n v := by unfold sqAvg avg; positivity
  rcases a.eq_or_lt with h|h
  · have p := cauchy n v r
    rw [← h] at p
    have q : prodAvg n v r = 0 := by nlinarith
    simp [moment,← h,q]
  · have k : sc v r (slope n v r) = fit n (sc v r t) (fun i => v i^2) := by
      funext i
      unfold fit
      rw [← estimate n v r t h]
      unfold sc
      ring
    rw [k,estimate n v r t h,delta,← mul_div_assoc]
    unfold meat sqAvg at *
    rw [div_div_div_cancel_right₀ h.ne']

theorem transfer (m : ℕ → ℕ) (x y : ℕ → ℕ → ℝ) {q : ℝ}
    (a : Tendsto (fun n => avg (m n) (x n)) atTop (𝓝 0))
    (b : Tendsto (fun n => sqAvg (m n) (x n)) atTop (𝓝 q))
    (e : Tendsto (fun n => sqAvg (m n) (y n-x n)) atTop (𝓝 0)) :
    Tendsto (fun n => avg (m n) (y n)) atTop (𝓝 0) ∧
    Tendsto (fun n => sqAvg (m n) (y n)) atTop (𝓝 q) := by
  have u : Tendsto (fun n => avg (m n) (y n-x n)) atTop (𝓝 0) := by
    apply vanish _ e
    intro n
    have s := cauchy (m n) (fun _ => 1) (y n-x n)
    have o : sqAvg (m n) (fun _ => 1) ≤ 1 := by
      by_cases h : m n = 0 <;> simp [sqAvg,avg,h]
    simp only [prodAvg,one_mul] at s
    exact s.trans (mul_le_of_le_one_left (by unfold sqAvg avg; positivity) o)
  have z := vanish (fun n => cauchy (m n) (x n) (y n-x n)) (by simpa using b.mul e)
  constructor
  · simp_rw [fun i => (moments (m i) (x i) (y i)).1]
    simpa using a.add u
  · simp_rw [fun i => (moments (m i) (x i) (y i)).2]
    simpa using (b.add (z.const_mul 2)).add e

theorem replace (m : ℕ → ℕ) (x y h : ℕ → ℕ → ℝ) {q u w : ℝ}
    (a : Tendsto (fun n => avg (m n) (x n)) atTop (𝓝 0))
    (b : Tendsto (fun n => sqAvg (m n) (x n)) atTop (𝓝 q))
    (e : Tendsto (fun n => sqAvg (m n) (y n-x n)) atTop (𝓝 0))
    (j : Tendsto (fun n => avg (m n) (h n)) atTop (𝓝 u)) (p : 0 < u)
    (k : Tendsto (fun n => sqAvg (m n) (h n)) atTop (𝓝 w)) :
    Tendsto (fun n => meat (m n) (y n) (h n)) atTop (𝓝 q) := by
  obtain ⟨c,d⟩ := transfer m x y a b e
  refine (transfer m y (fun n => fit (m n) (y n) (h n)) c d ?_).2
  have eq (i : ℕ) :
      sqAvg (m i) (fit (m i) (y i) (h i) - y i) =
        (delta (m i) (y i) (h i))^2 * sqAvg (m i) (h i) := by
    unfold sqAvg avg fit
    rw [← mul_div_assoc,mul_sum]
    exact congrArg (· / (m i:ℝ))
      (sum_congr rfl (fun _ _ => by simp only [Pi.sub_apply]; ring))
  simp_rw [eq]
  simpa [delta] using ((c.div j p.ne').pow 2).mul k

variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype K] {J : K → ℕ → Finset ℕ}
  {D : K → ℕ → ℕ → Ω → ℝ} {B : K → ℕ → Ω → ℝ}
  {X : ℕ → Ω → ℝ}

/-- A cross-fitted linear score z evaluated at the target and negative
    derivative h. Require consistency of two derivative moments, no
    root-n rate for those moments. -/
theorem consistent (v : Split P J D B) (z h : ℕ → Ω → ℕ → ℝ)
    (err : Error J D B X (fun n i w => z n w i))
    (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (i : MemLp (X 0) 2 P) (m : P[X 0] = 0) {u r : ℝ} (p : 0 < u)
    (a : TendstoInMeasure P (fun n w => avg n (h n w)) atTop (fun _ => u))
    (b : TendstoInMeasure P (fun n w => sqAvg n (h n w)) atTop (fun _ => r))
    (mv : ∀ n, AEMeasurable (fun w => meat n (z n w) (h n w)) P) :
    TendstoInMeasure P (fun n w => meat n (z n w) (h n w)) atTop (fun _ => Var[X 0; P]) := by
  have a₀ := Ratio.average ind idn measurable_id (i.integrable (by norm_num))
  have b₀ := Ratio.average ind idn (show Measurable (fun x : ℝ => x^2) by fun_prop) i.integrable_sq
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mv n).aestronglyMeasurable)).mpr
  intro s hs
  obtain ⟨j,hj,e⟩ := ((empirical v _ err).comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨k,hk,f⟩ := (a.comp (hs.comp hj).tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨l,hl,g⟩ := (b.comp ((hs.comp hj).comp hk).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨j ∘ k ∘ l,hj.comp (hk.comp hl),?_⟩
  filter_upwards [a₀,b₀,e,f,g] with w ha hb he hf hg
  let t := s ∘ j ∘ k ∘ l
  have ht : Tendsto t atTop atTop := (hs.comp (hj.comp (hk.comp hl))).tendsto_atTop
  rw [variance_eq_sub i,m,zero_pow (by decide : 2 ≠ 0),sub_zero]
  have ax : Tendsto (fun n => avg (t n) (fun i => X i w)) atTop (𝓝 0) := by
    rw [← m]
    exact ha.comp ht
  exact replace t (fun _ i => X i w) (fun n => z (t n) w) (fun n => h (t n) w)
    ax (hb.comp ht) (he.comp (hk.comp hl).tendsto_atTop) (hf.comp hl.tendsto_atTop) p hg

/-- Wald limit for the residual-on-residual fit, with the empirical
    second moment evaluated at the fitted slope and divisor n. -/
theorem student (v : Split P J D B) (V R : ℕ → Ω → ℕ → ℝ) (t : ℝ)
    (err : Error J D B X (fun n i w => sc (V n w) (R n w) t i))
    (ind : iIndepFun X P) (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (i : MemLp (X 0) 2 P) (m : P[X 0] = 0) {u r : ℝ} (p : 0 < u)
    (a : TendstoInMeasure P (fun n w => sqAvg n (V n w)) atTop (fun _ => u))
    (b : TendstoInMeasure P (fun n w => sqAvg n (fun j => V n w j^2)) atTop (fun _ => r))
    (ma : ∀ n, AEMeasurable (step J D B X n) P)
    (mv : ∀ n, AEMeasurable (fun w => meat n (sc (V n w) (R n w) t) (fun j => V n w j^2)) P)
    (pos : 0 < Var[X 0; P]) :
    TendstoInDistribution (fun (n : ℕ) w =>
      Real.sqrt n * (slope n (V n w) (R n w) - t) /
        (Real.sqrt (sqAvg n (sc (V n w) (R n w) (slope n (V n w) (R n w)))) / sqAvg n (V n w)))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have eq (n : ℕ) (w : Ω) : avg n (sc (V n w) (R n w) t) = step J D B X n w := by
    unfold avg step
    rw [← v.cover n (sc (V n w) (R n w) t)]
    apply congrArg (· / (n:ℝ))
    exact sum_congr rfl (fun k _ => sum_congr rfl (fun j hj => err k n j hj w))
  have e := consistent v (fun n w => sc (V n w) (R n w) t)
    (fun n w j => V n w j^2) err ind idn i m p a b mv
  simp_rw [pivot,eq]
  simpa only [sub_zero] using standardize (normal v X 0 ind idn i m ma) mv e pos

end
end TopicsSampling.Residual
