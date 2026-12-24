import Mathlib

namespace TopicsLean.Proxies

/-- Conditional averaging from a finite state space I to rows J.
    In probabilistic applications each row is a probability distribution. -/
def average {I J : Type*} [Fintype I] (k : J → I → ℝ) (f : I → ℝ) (j : J) :=
  ∑ i, k j i * f i

/-- Chapter 33, equation 8, within a fixed treatment and baseline stratum.
    k gives U | A=a,Z. w gives W | U and is stable across treatment and Z.
    Under the proxy restrictions and latent exchangeability the two sides
    of the observed bridge equation are k m and k (w h), with m the
    latent conditional potential mean. We work with those finite moments.
    Identification of the mean does not require injectivity of w. -/
theorem bridgeMean {U Z W : Type*} [Fintype U] [Fintype W]
    (k : Z → U → ℝ) (w : U → W → ℝ) (p m : U → ℝ) (h : W → ℝ)
    (complete : Function.Injective (average k))
    (bridge : ∀ z, average k m z = average k (average w h) z) :
    ∑ u, p u * m u = ∑ x, (∑ u, p u * w u x) * h x := by
  rw [complete (funext bridge)]
  simp only [average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- If two latent strata are mixed in equal proportions in every observed
    row at treatment a, a symmetric perturbation leaves the row mean fixed.
    At population proportions 3/4 and 1/4 it changes the target. -/
theorem incompleteExample :
    let k : Bool → Bool → ℝ := fun _ _ => 1/2
    let p : Bool → ℝ := fun i => if i then 3/4 else 1/4
    let m : Bool → ℝ := fun i => if i then 1 else 0
    let n : Bool → ℝ := fun _ => 1/2
    average k m = average k n ∧ (∑ i, p i * m i) - (∑ i, p i * n i) = 1/4 := by
  dsimp only
  constructor
  · funext z; norm_num [average, Fintype.sum_bool]
  · norm_num [Fintype.sum_bool]

end TopicsLean.Proxies
