# A sharp two-thirds bound for k-stable roommate matchings

Author: dIHlHIb. Research draft, 24 December 2026. [Paper](paper.pdf), [TeX source](paper.tex).

## Question

Each of n people ranks some of the others as roommates. Ties and incomplete lists are allowed, acceptability is mutual,
n may be odd, and people may stay alone. A matching is *k-stable* if no other matching is strictly preferred by at least k
people. For which k does a k-stable matching always exist?

## Answer

There is always a matching against which at most floor(2n/3) people can gain at once, so a k-stable matching exists for
every k > 2n/3. For every n except 2 some instance forces floor(2n/3), so no smaller constant works. That lower
bound 2/3 is already implicit in the work of Aziz, Csáji and Cseh, see below. For n = 2 the value is 0. The matching is
found in O(n^3) time and comes with a certificate that is checked in O(n^2) time.

## Prior work

- Haris Aziz, Gergely Csáji and Ágnes Cseh, *Computational Complexity of k-stable Matchings*, ACM Transactions on Economics
  and Computation 13(1), article 5 (2025), [doi:10.1145/3708507](https://doi.org/10.1145/3708507). They introduced the
  notion, which extends the majority stability of Ashutosh Thakur (2021), proved the bound 5n/6, and proved hardness for
  fixed fractions below 2/3. On page 5:22 they conjecture polynomial solvability from 2/3 up to 5/6. Their cyclic triangles already contain the constant 2/3 as a lower bound, with the
  exact value floor(2n/3) when n is a multiple of 3.
- Jimmy J. M. Tan (1991) introduced the stable partitions behind the bound 5n/6. They are not used here.
- Angelo Fanelli and Luca Moscardelli (2025) and later authors use the word "k-stable" for a different notion, in which
  blocking pairs must improve by at least k ranks.

New here, as far as a literature search in December 2026 could tell: the upper bound floor(2n/3) with its algorithm,
and the matching lower bound for the other n, except n = 2.

## Check

One command, about 5 seconds, Python 3.9 or newer, standard library only:

```sh
python3 -B check.py
```

It should end with `All checks passed.` An optional second check in C was written separately from the text of the paper
and takes a few seconds:

```sh
cc -O2 -o independent independent.c && ./independent
```

- `construct.py`: the construction. `construct(rows)` takes one dictionary per person (acceptable partner to integer rank, smaller
  is better, equal means tied) and returns the list of partners, with `None` for single people.
- `exact.py`: exact best alternative matching, and the lower-bound examples against every starting matching up to n = 9.
- `check.py`: all weak orders on all acceptability graphs up to n = 4, and 825 further inputs up to n = 67.
- `alternate.py`: a second, slower implementation with another processing order.
- `independent.c`: tests every invariant of the proof at every step, all strict complete lists for n = 5, random lists up to n = 10,
  and the exact optimum for n = 5 without the construction.

## Limits

- The case k = 2n/3 exactly is not settled in this paper. Both yes- and no-instances exist there. The later draft [Roommate matchings at the exact two-thirds threshold](https://github.com/dIHlHIb/roommates-exact-two-thirds-hardness) proves that deciding it is NP-complete.
- The bound is a worst case. The matching found need not be the best one for a given instance.
- The existence theorem is proved in the paper and in Lean. The running time in machine steps is proved only in the paper. The programs check small cases only.
- Proofs, programs and text were produced with heavy use of AI systems. There was no human review and no journal review.
  There were exactly two independent AI reviews, each of which re-derived the proof. The first also revised the text.

## Lean coverage

[`Room.main`](lean/Main.lean) proves the exact worst-case value for every n ≥ 1, including 0 for n = 2. It proves that
a matching with a certificate exists for every instance with ties and incomplete lists, and that strict complete lists
attain the bound. Lean also proves the integer stability thresholds. Both finite cycles are checked in the kernel.

The Lean proof uses a **variant** of the paper's construction that works directly with ties. For n ≥ 3, Lean proves
that there exists a run yielding the matching and certificate in at most n rounds, with at most 2n³ preference entries
consumed across both scans. For n = 1 or 2 the proof gives the matching directly.
The counts exclude choosing the next row, bookkeeping and machine time. Only the paper argues the O(n³) running time.

Lean proves the [certificate verifier](lean/Algorithm.lean) correct and gives a count of at most 3n² table entries.
The proof does not model machine time. The O(n²) running-time argument is in the paper only. Lean does not verify
the Python or C programs.

Run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. The script rebuilds every
module and compares the sorted [axiom reports](lean/AXIOMS.txt) exactly. See [STATUS.md](STATUS.md) for the precise
statements and what the counts include.

The formalization was written with heavy use of AI systems. No human expert or journal has reviewed this work.

## Licence

Code: MIT. Text: CC BY 4.0. See [LICENSE](LICENSE).
