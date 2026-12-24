# Topics on Econometrics and Causal Inference in Lean

Read the [controlled direct effect review](https://xiangao.github.io/econometrics-guide/lean/review.html#book-four). The [two-arm theorem](sampling/TopicsSampling/ControlledArms.lean) uses integrability, consistency, sequential conditional independence and positive cell probabilities. [ControlledBase](sampling/TopicsSampling/ControlledBase.lean) adapts the cell argument from the [R causal econometrics library](https://github.com/xiangao/causal_econometrics_guide/tree/master/lean/oracle-clt/ProfileInference). The [continuous counterexample](sampling/TopicsSampling/MediationDiagonal.lean) compares two bounded response schedules with identical observations and different fixed-level effects.

The [main inventory](output/theorems.csv) and the [sampling inventory](output/sampling-theorems.csv) distinguish 1,909 new results and 75 reused lemmas.

## Building the proofs

Use the Lean toolchain selected by each folder. From this directory run

```sh
lake exe cache get
lake build
cd sampling
lake exe cache get
lake build
```

The two manifests pin mathlib separately. The inventories record axiom dependencies. Interpreting each theorem also requires comparing the hypotheses with the chapter.
