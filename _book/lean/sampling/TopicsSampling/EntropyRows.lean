module
public import TopicsSampling.EntropyScore

@[expose] public section
open Real Finset MeasureTheory ProbabilityTheory
namespace TopicsSampling.Entropy
variable {G S Ω : Type*} [Fintype G] (X : ℕ → Ω → S)
  (H K : S → Mass G) (r m : Mass G)

noncomputable def table (n : ℕ) (ω : Ω) : Mass G :=
  fun j d => Ratio.avg X (fun s => H s j d) n ω
noncomputable def row (s : S) := parts m (target r m) (H s) (K s)

theorem scaled (n : ℕ) (ω : Ω) :
    sqrt n • parts m (target r m) (table X H n ω) (table X K n ω) =
    (sqrt n)⁻¹ • ∑ i ∈ range n, row H K r m (X i ω) := by
  have h : sqrt n * (n:ℝ)⁻¹ = (sqrt n)⁻¹ := by
    nth_rw 2 [← sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    by_cases hs : sqrt n = 0
    · simp [hs]
    field_simp
  ext j
  let f : Vec G →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Option G => ℝ) j
  rw [PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul]
  rw [show (∑ i ∈ range n, row H K r m (X i ω)) j =
      ∑ i ∈ range n, row H K r m (X i ω) j from map_sum f _ _]
  cases j with
  | none =>
    simp only [parts,table,Ratio.avg,row,WithLp.ofLp_toLp,sum_sub_distrib,
      div_eq_mul_inv,← mul_assoc,← sum_mul]
    rw [sum_comm (s := range n),sum_comm (s := range n)]
    simp only [← mul_sum]
    rw [← h]
    ring
  | some j =>
    simp only [parts,table,Ratio.avg,row,WithLp.ofLp_toLp,sum_sub_distrib,← mul_sum,div_eq_mul_inv]
    rw [← h]
    ring

variable [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}

theorem tableMeas (idn : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h : ∀ j d, Measurable (fun s => H s j d)) (n : ℕ) :
    AEMeasurable (table X H n) P :=
  aemeasurable_pi_iff.mpr fun j => aemeasurable_pi_iff.mpr fun d => Ratio.avgMeas idn (h j d) n

omit [MeasurableSpace S] in
theorem centered [Nonempty G] (pos : Positive r)
    (ih : ∀ j d, Integrable (fun ω => H (X 0 ω) j d) P)
    (ik : ∀ j d, Integrable (fun ω => K (X 0 ω) j d) P)
    (eh : ∀ j d, ∫ ω, H (X 0 ω) j d ∂P = r j d)
    (ek : ∀ j d, ∫ ω, K (X 0 ω) j d ∂P = r j d*m j d)
    (ir : Integrable (row H K r m ∘ X 0) P) :
    ∫ ω, (row H K r m ∘ X 0) ω ∂P = 0 := by
  ext j
  let f : Vec G →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Option G => ℝ) j
  change f (∫ ω, (row H K r m ∘ X 0) ω ∂P) = 0
  rw [← f.integral_comp_comm ir]
  change (∫ ω, row H K r m (X 0 ω) j ∂P) = 0
  cases j with
  | some j =>
    simp only [row,parts,WithLp.ofLp_toLp]
    rw [integral_sub (ik j false) ((ih j false).const_mul _),integral_const_mul,eh,ek]
    ring
  | none =>
    simp only [row,parts,WithLp.ofLp_toLp]
    rw [integral_finsetSum (f := fun j ω => K (X 0 ω) j true -
      (m j false + target r m)*H (X 0 ω) j true) univ
        (fun j _ => (ik j true).sub ((ih j true).const_mul _))]
    simp_rw [integral_sub (ik _ _) ((ih _ _).const_mul _),integral_const_mul,eh,ek]
    have e (j) : r j true*m j true - (m j false+target r m)*r j true =
        r j true*(m j true-m j false) - target r m*r j true := by ring
    simp_rw [e]
    rw [sum_sub_distrib,← mul_sum,← share,target,div_mul_cancel₀ _ (sharePos pos).ne',sub_self]

end TopicsSampling.Entropy
