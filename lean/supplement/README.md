# The 74/27 converse for the three-user channel

[MimoEntropy.lean](MimoEntropy.lean) proves the numerical bound in Proposition 6 of *When are pairwise bounds sharp for constant MIMO interference channels?* from the finite-entropy formula. The checked statement is

```lean
theorem Mimo.sum_dof {d : Mimo.Rates} (h : d ∈ Mimo.bitRegion) :
    d.1 + d.2.1 + d.2.2 ≤ 74/27
```

The formalization includes the probability laws, entropy inequalities, three specific shared-input arguments, all six projected entropy increments, the channel matrices in coordinates, normalization in bits, downward boxes and passage to the closure. It uses no supplied information inequality.

## Scope

The single external step in applying this result to a Gaussian channel is the identification of the operational degrees-of-freedom region with the finite-entropy region. That is Theorem 1 of Grenfell, *Degrees of freedom for every constant real Gaussian interference channel*. This file does not prove that coding theorem, the algebraic idempotent and module statements, or sharpness of 74/27.

## Replay

Run the following command from this directory. The argument points to an existing mathlib package cache with its dependencies.

```sh
./replay.sh /absolute/path/to/.lake/packages
```

The checked environment uses Lean 4.37.1 and mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Set `LEAN_BIN` to select a Lean binary installed outside the standard Elan toolchain directory. It uses a single reduced-priority worker, treats warnings as errors, and performs no downloads. No generated proof object or neighboring source file is required.

The checked source has SHA-256 `374234d9547531b0bb24c8d9d0a1afbfc4450ce85304b3afd5eb5ab2cd778d4b`. All nine dependency reports list only `propext`, `Classical.choice` and `Quot.sound`.

## Probability model

A law assigns positive real weights of sum one to an arbitrary finite sample space. Use the positive support to omit zero-probability atoms. A random variable may identify many atoms, so output probabilities are full fibre masses. `Experiment` takes three separate laws and three maps to pairs of real numbers. Their product law supplies independence. The outputs use direct gains diag(√2,1), √2 I and √2 I. The sole nonidentity cross gain maps (x,y) to (−x+y,−y).

## Theorem map

Names below are in the namespace `Mimo`.

| Step | Declaration | Checked content |
|---|---|---|
| Shannon inequality | `Weights.shannon`, `Law.shannon` | Submodularity from weighted fibre sums and log x ≤ x − 1. Its functional form uses deterministic reconstructions. |
| Independent samples | `Law.prod_joint`, `prod_split` | Product entropy additivity follows from factorization of fibre masses. |
| Shared-input data processing | `Split.shared_input` | If two observations determine a combined signal, adding the shared input allows recovery of all inputs. A second submodularity inequality bounds what the combined signal must reveal. |
| Three applications | `shared_B`, `shared_A`, `shared_C` | The recovered combinations are A+C+JB, B+C−JA and A−B+JB+JC. Both the lower and upper bounds are proved in each case. |
| Projected additions | `Split.processing`, `six_increments` | Bound H(a+b+c) from each of H(a+c), H(b), H(b+c), H(a), H(a+b) and H(c). |
| Tao’s sum–difference inequality | `sum_difference_three`, `tao`, `tao_inputs` | Construct an independent copy z of x and swap equal-law factors. The proof derives the entropy triangle inequality and both bounds on H(x+y−z), giving H(x+y)+H(x)+H(y) ≤ 3H(x−y). |
| Rate inequalities | `three_t_bounds`, `first_projection`, `eliminate`, `information_bound` | The first output’s second coordinate is a+b+c. The three resulting inequalities have coefficient rows (4,3,4), (3,4,4) and (13,13,11) with right sides 10, 10 and 34 after normalization. |
| Formula and closure | `Experiment.raw`, `Experiment.bound`, `converse`, `bitRegion_eq`, `sum_dof` | The six coordinate entropies determine N. At positive N the bound holds throughout each box. The origin and closure preserve it. Conversion from nats to bits leaves the whole region unchanged. |

## Attribution

The partition definitions and direct proof through `Weights.shannon` are adapted from Mack Grenfell’s *Curved intersections of self-similar sets on the line*, Lean file `Entropy.lean`, SHA-256 `5616a27629898bcf259ad51215b30d78dc3ef518e6923576d81634bb9c7f343d`. The adaptation is included in full. OpenAI Codex prepared the verification under Mack Grenfell’s direction. No human mathematical review is claimed.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
