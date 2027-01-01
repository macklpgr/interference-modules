# When are pairwise bounds sharp for constant MIMO interference channels?

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.1.0](https://github.com/macklpgr/interference-modules/releases/tag/v1.1.0)

We consider constant real Gaussian interference channels with the same number of antennas at every terminal. Each cross link is absent or invertible. Assuming the normalized interference algebras have finite representation type, we characterize the achievable tuples that attain equality on every interference edge. The criterion assigns nonnegative weights to indecomposable modules and tests them against real subspaces at each receiver. With invertible direct links, testing the point where each user gets half the antenna count determines whether the pairwise bounds describe the entire degrees-of-freedom region. The proof uses Grenfell’s finite-entropy formula. In a three-user example with two antennas, the idempotent inequalities pass but the sum is at most 74/27 instead of three.

## Changes since [v1.0.0](https://github.com/macklpgr/interference-modules/releases/tag/v1.0.0)

Improves the sum bound in the two-antenna example from 14/5 to 74/27 using two additional interference estimates and Tao’s sum–difference inequality. Updates the exact arithmetic check. Sharpness remains open.

## Scope and verification

Run `python3 -B check/check.py` with Python 3.9 or later. It checks the two module dimensions at the obstructing line and the exact combination of entropy inequalities in Proposition 6. The inequalities and the general theorems have written proofs. Theorem 1 of Grenfell, Degrees of freedom for every constant real Gaussian interference channel (2026, v1.0.0), is a preprint input. No algorithm for arbitrary real data or sharpness of 74/27 is claimed.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean now derives 74/27 from arbitrary independent finite input laws. The proof includes the shared-input estimates, Tao’s sum–difference inequality, normalization and passage to the closure. Applying this bound to the Gaussian channel still uses the finite-entropy formula in the constant interference paper. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Lean proves the idempotent inequalities, module obstruction and 74/27 sum bound in Proposition 6 for the finite-entropy region. The auxiliary no_half_profile implication has incompatible entropy hypotheses even without the profile. Proposition 6 uses independent bounds. The transfer to Gaussian rates uses the separate constant-interference theorem. There is no formal bridge between the two projects yet. The general characterization in Theorems 1 and 2 remains incomplete in Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the arguments and wrote the paper under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/interference-modules/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
