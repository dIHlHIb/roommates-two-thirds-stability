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

- The case k = 2n/3 exactly is not settled. Both yes- and no-instances exist there, so this part of the conjecture stays open.
- The bound is a worst case. The matching found need not be the best one for a given instance.
- The existence proof is on paper and not formally verified. Lean covers only the parts named below. The programs check
  small cases only.
- Proofs, programs and text were produced with heavy use of AI systems. There was no human review and no journal review.
  There were exactly two independent AI reviews, each of which re-derived the proof. The first also revised the text.

## Partial Lean proof

Lean proves the lower bound: for every n except 2 there is an instance in which every matching can be improved for at least
floor(2n/3) people at once. It proves the value 0 for n = 2. It also proves that a certificate of the stated kind guarantees at
most floor(2n/3) gains. It does **not** prove that every instance has such a certificate. So the main existence claim, the
construction and its running time rest on the paper.

Run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. It takes a few seconds. See
[STATUS.md](STATUS.md) for the statement comparison and the two theorems that rely on native evaluation.

## Licence

Code: MIT. Text: CC BY 4.0. See [LICENSE](LICENSE).
