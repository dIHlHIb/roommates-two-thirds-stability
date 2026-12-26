# Lean coverage

| Claim of the README and paper | Coverage |
|---|---|
| For every n ≠ 2 some instance forces floor(2n/3) gains against every matching | **PROVED in full** by `sharp` in [Lower.lean](lean/Lower.lean), with incomplete lists |
| Strict complete lists attain the worst-case value | **PROVED** by [`worst`](lean/Complete.lean) with value 0 for n = 2 and floor(2n/3) otherwise. |
| For n = 2 the value is 0 | **PROVED in full** by `two` in [Two.lean](lean/Two.lean) |
| Lemma 1 and the certificate of §5: a certificate implies at most floor(2n/3) gains in any other matching, with ties and incomplete lists | **PROVED in full** by `certified` in [Room.lean](lean/Room.lean), in the edge form of §5 |
| Every instance has a matching with at most floor(2n/3) gains | **PROVED** by `upper`. `main` pairs this with the strict complete lower bound at every n ≥ 1. |
| Growing the stars | **PROVED** for a variant that works directly with ties by `exchange`, `popular`, `promotion`, `repair` and `stars`. |
| Construction in O(n³) time | **PARTLY PROVED**. For n ≥ 3, [`construction`](lean/Rounds.lean) and [`algorithm`](lean/Algorithm.lean) prove the existence of a run of the variant that works directly with ties. It yields the matching in at most n rounds and consumes at most 2n³ preference entries. Choosing the next row, bookkeeping and machine time are outside the count. Only the paper argues the O(n³) running time. |
| O(n²) certificate checking | **PARTLY PROVED**. [`verification` and `countChecks`](lean/Algorithm.lean) prove correctness and a count of at most 3n² table entries for n ≥ 1. Lean does not model machine time. Only the paper argues the O(n²) running time. |
| Corollary: a k-stable matching exists for every k > 2n/3 | **PROVED** by `stable` |
| Corollary: for fixed c < 2/3 and large n some instance has no ⌈cn⌉-stable matching | **PROVED** for n ≠ 2 and every integer threshold up to floor(2n/3) by `unstable`. `fraction` gives the stated size condition with a positive rational c and an explicit ceiling. |
| Boundary complexity, Python and C programs, earlier work | **NOT covered** |

## Reading the statements

* People are 0, …, n−1. A score p i j is a natural number. Zero means that j is not acceptable to i, and p i i = 0 stands for being alone. Among acceptable partners a larger score is better and equal scores are ties. Every weak order of acceptable partners can be written this way. `Instance` requires p i i = 0 and mutual acceptability.
* A matching sends each person to the partner, or to themselves when single. `Legal` requires a symmetric map with acceptable pairs.
* `gains n p m a` counts the people who strictly prefer their situation in a to that in m. Losers are not subtracted.
* `Forces n k` says that some instance has, for every legal matching m, a legal matching a with at least k gains. `sharp` proves `Forces n (2*n/3)` for all n ≠ 2, with the division rounded down.
* `Certificate n p m c` gives each person i a natural allowance c i. The sum is at most 2n/3, and on every acceptable pair the number of gains is at most the sum of the two allowances. The paper's certificate is the case of allowance 0 on L and 1 outside L, with |L| ≥ n/3.
* [Checks.lean](lean/Checks.lean) gives a certificate for the cyclic triangle, so the hypotheses of `certified` can hold, and concludes that both bounds are attained for this instance.

The proof of `sharp` joins disjoint instances. The triangle forces two gains and the five-cycle three. Both are settled by trying all partner maps in the kernel. `completion` orders ties by index, places unacceptable partners below acceptable ones and projects each competing matching back to the original instance.

## Constructing the upper bound

The proof works directly with ties and scores of zero. A plan assigns each leaf to one center. In a tight plan any partner preferred by a leaf is a center whose leaves all score at least as well as the applicant. A loose plan allows that partner to be free. Moving the best willing leaf to a free agent raises the sum of the leaf scores and preserves or increases the number of participants. This repairs a loose plan.

At maximum participation, prefer a tight plan maximizing the sum of the centers’ scores for their leaves. A free agent can then choose a noncenter satisfying the same protection condition. Otherwise exchanging that agent for a lower-ranked leaf improves the sum. `popular` counts requests for noncenters. When there are too few centers, one noncenter can take one or two requesters and increase participation after repair. `extract` keeps one chosen leaf per center and deletes unacceptable pairs, preserving the original scores. `exampleTies` uses a tied triangle and one isolated agent. `exampleThree` checks the full theorem at n = 3.

## Counting work

The paper breaks ties before constructing the matching. The Lean variant works directly with ties. For n ≥ 3, `algorithm` proves the existence of a run from empty stars that yields the matching and allowances. For n = 1 or 2, `Output` gives the matching directly with both counts zero. `runExample` uses the tied instance and `triangleAudit` evaluates the verifier.

Each round has two scans, one for proposals and one for repair. Each [scan](lean/Scan.lean) starts with n rows of n entries in nonincreasing score order. Each transition consumes one entry from the chosen row. Thus each scan consumes at most n² entries. The run has at most n rounds, so it consumes at most 2n³ preference entries in total. These counts exclude sorting, choosing the next row, bookkeeping and machine time. The O(n³) running-time argument applies to the construction in the paper.

`verification` proves that the executable `verify` accepts exactly when `Certificate` holds. The count in `countChecks` includes n partner tests, n allowance summands and n² ordered pairs in the edge table. Their sum is at most 3n² for n ≥ 1. This is a bound on table entries. The O(n²) machine-time argument appears only in the paper.

## Rebuilding and trust

Run `sh check.sh` here with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. The script builds the modules one at a time in a fresh temporary directory using the installed standard library. It checks for one report per `#print axioms` command, sorts the reports including duplicates and compares the result byte for byte with [AXIOMS.txt](lean/AXIOMS.txt).

Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Both the triangle and the five-cycle use kernel reduction. No proof uses native evaluation.

The formalization was written with heavy use of AI systems. No human expert or journal has reviewed this work.
