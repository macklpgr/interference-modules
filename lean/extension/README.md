# Module dimensions and the two-antenna gap

[InterferenceModules.lean](InterferenceModules.lean) imports all results and lists their main axiom reports. General results use `Interference`. The example uses `Interference.Antenna`.

## Proposition 6

[`Antenna.propositionSix`](AntennaExample.lean) combines the rank test for every idempotent in M₂(ℚ[ε]/(ε²)), failure of the module test at receiver one and the sum bound 74/27 on `Mimo.bitRegion`. The numerical part uses the released `Mimo.sum_dof`. `signals` checks the channel coordinates.

* [AntennaAlgebra](AntennaAlgebra.lean) proves faithfulness, generation by the exceptional cross gain, inverse and projection closure, and noncommutation with the first direct gain.
* [ChainTypes](ChainTypes.lean) proves `simple_type`, `regular_type`, `distinct_types` and `classify`. Indecomposability means nonzero with only trivial idempotent endomorphisms.
* [BlockRanks](BlockRanks.lean) proves `proper_rank` and `idempotent_rank` for the real block action. The latter allows any lower diagonal entry in the direct gain, with upper entry √2.
* [AntennaModules](AntennaModules.lean) proves `dim_test`. On the horizontal line, the rational test dimension is dim T + dim ker ε for every finite-dimensional rational module with compatible dual-number action. This gives 2 and 3 for the two types. [`pairTest`](PairReceiver.lean) identifies this space with the general receiver space at arity two. [`weighted_gap`](ModuleGap.lean) gives at least 3/2 for **any** finite family with nonnegative weights and mass one.

## Steps toward Theorem 2

### Section 5 and Lemma 3

A presentation is a surjection from a finite free left module over any ring. The observation restricts a random linear assignment to the relation submodule.

[`transfer_value` and `exact_sequence`](CharacterLaws.lean) require positive normalizers, convergent normalized conditional entropies on the supplied presentations and `SmallMasks` (each fixed matrix has vanishing normalized excess on independent samples). [`free_value`](PresentationValues.lean) uses the one-generator entropy limit. [`remaining_add`](AdditiveValues.lean) proves finite additivity on product laws. `direct_sum` uses `ProductSamples`, independent concatenation up to weight-preserving relabeling. [`Antenna.chain_weights`](ChainWeights.lean) derives the two nonnegative coefficients from the simple and free limits.

### Sections 4 and 6

[`evaluation`](ReceiverEvaluation.lean) proves the weighted Hom dimension identity for a finite list of finitely generated modules, each finite-dimensional over its own commuting field, with any real linear receiver block of finite arity.

[`shared_necessity`](SaturatedOutput.lean) derives mass and all subspace budgets for one participating component. It assumes positive normalizers, convergence on every presentation to the weighted sum of Hom dimensions (`Profile`), the upper masking estimate `Mask`, one-generator and total output entropy limits, and separating real coordinates with a common nonnegative entropy cap whose ratio to the normalizer tends to one. The real output space is finite-dimensional. [`Antenna.no_half_profile`](HalfPoint.lean) applies this implication to incompatible hypotheses at receiver one. It is an illustration of the contradiction argument. It does not establish that the saturation and masking hypotheses can be realized independently of the profile. Proposition 6 uses the direct module and entropy bounds above.

### Section 8

[`no_shrinking`](SlotMaps.lean) proves the rank hypothesis of Lemma 4 for the explicit rational family on a finite-dimensional rational message space with finite-dimensional real output. It takes finite spanning lists of intertwiners, finite rational coefficient spaces, jointly injective grouped projections into boxes defined by separating field-linear coordinates, slot counts satisfying the allocation bounds, and the subspace budgets. The module actions commute with the respective field actions and with real scalars on the output.

## Remaining scope

The general character expansion, derivation of the entropy hypotheses from tight edges, remaining component cases, stacking lemma and coding construction are outside these proofs. This leaves Theorems 1 and 2 incomplete in Lean. Applying the finite-entropy bound to operational Gaussian rates still requires Grenfell’s formula.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
