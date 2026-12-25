# Partial Lean proof

| Claim of the README and paper | Coverage |
|---|---|
| For every n ≠ 2 some instance forces floor(2n/3) gains against every matching | **PROVED in full** by `sharp` in [Lower.lean](lean/Lower.lean), with incomplete lists |
| The same bound attained by strict complete lists | **NOT covered**. The Lean instances are disjoint cycles in which only neighbours are acceptable |
| For n = 2 the value is 0 | **PROVED in full** by `two` in [Two.lean](lean/Two.lean) |
| Lemma 1 and the certificate of §5: a certificate implies at most floor(2n/3) gains in any other matching, with ties and incomplete lists | **PROVED in full** by `certified` in [Room.lean](lean/Room.lean), in the edge form of §5 |
| Every instance has a matching with at most floor(2n/3) gains | **NOT covered**. Lean does not prove that a certificate always exists |
| Growing the stars, the algorithm, O(n³) and O(n²) times | **NOT covered** |
| Corollary: a k-stable matching exists for every k > 2n/3 | **NOT covered** |
| Corollary: for fixed c < 2/3 and large n some instance has no ⌈cn⌉-stable matching | **NOT covered** as a statement. It follows from `sharp` by the arithmetic in the paper |
| Case k = 2n/3, Python and C programs, earlier work | **NOT covered** |

## Reading the statements

* People are 0, …, n−1. A score p i j is a natural number. Zero means that j is not acceptable to i, and p i i = 0 stands for being alone. Among acceptable partners a larger score is better and equal scores are ties. Every weak order of acceptable partners can be written this way. `Instance` requires p i i = 0 and mutual acceptability.
* A matching sends each person to the partner, or to themselves when single. `Legal` requires a symmetric map with acceptable pairs.
* `gains n p m a` counts the people who strictly prefer their situation in a to that in m. Losers are not subtracted.
* `Forces n k` says that some instance has, for every legal matching m, a legal matching a with at least k gains. `sharp` proves `Forces n (2*n/3)` for all n ≠ 2, with the division rounded down.
* `Certificate n p m c` gives each person i a natural allowance c i. The sum is at most 2n/3, and on every acceptable pair the number of gains is at most the sum of the two allowances. The paper's certificate is the case of allowance 0 on L and 1 outside L, with |L| ≥ n/3.
* [Checks.lean](lean/Checks.lean) gives a certificate for the cyclic triangle, so the hypotheses of `certified` can hold, and concludes that both bounds are attained for this instance.

The proof of `sharp` joins disjoint instances. The triangle forces two gains and the five-cycle three. Both are settled by trying all partner maps.

## Rebuilding and trust

`sh check.sh` rejects proof holes and added axioms in the sources, builds in a fresh temporary directory with the installed standard library and compares the reports with [AXIOMS.txt](lean/AXIOMS.txt). Nothing is downloaded.

The theorems use only `propext`, `Classical.choice` and `Quot.sound`, with two exceptions. The five-cycle is checked with `native_decide`, so **`Room.five` and `Room.sharp` depend on `Lean.ofReduceBool`** and trust the Lean compiler and runtime. `certified`, `two` and `triangle` do not.

As with the paper, the formalization and its review used AI systems extensively. No human expert or journal has reviewed this work.
