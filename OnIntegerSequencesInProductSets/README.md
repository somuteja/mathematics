# On integer sequences in product sets

Lean 4 formalization of Sai Teja Somu, [*On integer sequences in product sets*](OnIntegerSequencesInProductSets.pdf), *Journal of Number Theory* **180** (2017), 756–768. [Published article](https://doi.org/10.1016/j.jnt.2017.06.001)

The entry point is [ProductSets.lean](ProductSets.lean). All project declarations are in the `ProductSets` namespace.

**Theorem 2.8 and Theorem 3.2 are proved unconditionally.** The project also proves sharpness in Theorem 3.2 and an independent bound for Fibonacci values in complex product sets.

**Theorem 3.4 has one external mathematical input.** The proof takes the Lucas primitive-divisor theorem of Bilu, Hanrot and Voutier, reference [1] in the article, as an explicit argument `ref1 : BHV`. The project proves the deduction from [1] to the stated bound. It does not prove [1] itself. The definition of [`BHV`](ProductSets/Pairs.lean) is a proposition about prime divisors of recurrence terms and makes no reference to product sets.

## Verification

The project pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. With Elan installed, run these commands from the directory containing `lakefile.toml`. The first command downloads cached Mathlib artifacts and can be skipped if they are already available.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v ProductSets
```

[Audit.lean](Audit.lean) checks every declaration in the project modules, including auxiliary proofs. It fails if an axiom outside `propext`, `Classical.choice`, and `Quot.sound` occurs in the dependency closure. This excludes `sorryAx`. It prints the main statements so that hypotheses can be inspected separately from axiom dependencies. The last command replays the compiled declarations through Lean's kernel.

## Correspondence with the article

| Paper | Lean declaration | What is checked |
| --- | --- | --- |
| §1 and Theorem 2.8 | [`Block`](ProductSets/Short.lean), [`theorem_2_8`](ProductSets/Polynomial.lean), [`all_lengths`](ProductSets/Bounds.lean) | All three cases for complex product sets, with constants uniform in the starting index and the finite set |
| Lemma 2.1 and Corollary 2.2 | [`many_large`](ProductSets/Large.lean), [`corollary_2_2`](ProductSets/Corollaries.lean) | An alternative estimate proves the positive-proportion conclusion for distinct nonzero values. The specific residue class and constant in Lemma 2.1 are not asserted separately. |
| Lemma 2.3 and Corollary 2.4 | [`corollary_2_4`](ProductSets/Corollaries.lean) | For any nonconstant polynomial and fixed γ > 1, a positive proportion of distinct values have a prime divisor above R when r ≥ R^γ. This includes the linear case. |
| Lemma 2.5 and Corollary 2.6 | [`corollary_2_6`](ProductSets/Interval.lean) | For a nonzero polynomial with a linear divisor and r ≤ R^γ, more than cR/log R distinct nonzero values have a prime divisor in (R/2, R]. |
| Lemma 2.7 | [`lemma_2_7`](ProductSets/Selection.lean) | A list of selected vertices, each paired with a neighbor absent from all earlier neighborhoods |
| Lemma 3.1 | [`gcd_fib_sq_lt`](ProductSets/Fibonacci.lean) | For 0 < m < n and n > 2, gcd(Fₘ,Fₙ)² < Fₙ |
| Theorem 3.2 | [`fibonacci_bound`, `fibonacci_sharp`](ProductSets/Fibonacci.lean) | At most the cardinality of B, with equality attainable at every cardinality |
| Lemma 3.3 | [`lemma_3_3`](ProductSets/Pairs.lean), [`late_bound`](ProductSets/Lucas.lean) | A primitive divisor rules out the alternating product identity (20). The edge count is proved directly for any finite set of late indices. |
| Theorem 3.4 | [`theorem_3_4`](ProductSets/Pairs.lean) | Given [1], the number of distinct Lucas values is strictly below twice the cardinality of B plus 30. |
| Complex Fibonacci case | [`complex_fibonacci_bound`](ProductSets/Dominant.lean) | For nonempty B the upper bound is twice its cardinality plus 2, independent of [1]. |

## Statements and conventions

For a finite set B, `InProduct B z` means that some x and y in B satisfy xy = z. Equal factors are allowed. For natural numbers r and R, `Block P B r R` requires this membership for each integer polynomial value P(n) with r < n ≤ r + R, cast into the complex numbers.

[`UniformBound`](ProductSets/Polynomial.lean) chooses a positive real constant and a threshold for R before quantifying over r and B. The fixed polynomial is nonconstant with positive leading coefficient. An irreducible factor is taken in ℤ[X].

1. If a factor has degree at least two, R ≤ C·#B for all sufficiently large R. The constant depends only on P.
2. Otherwise, fix γ > 1. For r > R^γ the bound is R ≤ C·#B.
3. For r ≤ R^γ the bound is R ≤ C·#B·log(#B). The last two constants may depend on P and γ.

[`all_lengths`](ProductSets/Bounds.lean) absorbs short blocks into the constants. The logarithmic case then assumes #B ≥ 2 because log 1 = 0. The asymptotic statement `theorem_2_8` has no size restriction on B.

Both sequence counts start at index 1 and count distinct values. In particular, F₁ = F₂ counts once and F₀ is excluded. For Lucas sequences, [`lucasU`](ProductSets/Pairs.lean) uses U₀ = 0, U₁ = 1 and Uₙ₊₂ = P·Uₙ₊₁ − Q·Uₙ. The parameters are nonzero coprime integers with nonzero discriminant and no zero term at positive index. This is the nondegenerate first-kind convention used for the primitive-divisor input.

## Proof guide

- [Ideals](ProductSets/Ideals.lean) counts multiples of prime ideals using Mathlib's asymptotic for integral ideals of bounded norm. [Field](ProductSets/Field.lean) uses a scaled integral generator and Kummer–Dedekind to bound the weighted root count, including for nonmonic polynomials. This supplies the one-sided estimate needed in place of the paper's prime ideal theorem calculation.
- [Residues](ProductSets/Residues.lean) proves uniqueness of lifting outside finitely many exceptional primes. [Smooth](ProductSets/Smooth.lean) sums the prime-power contributions. [Growth](ProductSets/Growth.lean) and [Large](ProductSets/Large.lean) compare them with the growth of polynomial values on a subinterval.
- [Short](ProductSets/Short.lean) uses primes in (S/16, S] for S = ⌊R/2⌋ to prove the logarithmic bound. [Interval](ProductSets/Interval.lean) separately proves the article's narrower prime interval by bounding the central binomial coefficient.
- [Cuts](ProductSets/Cuts.lean) counts edges using cuts in two copies of B. A suitable prime separates the endpoints of a chosen edge. Only edges divisible by that prime can cross the cut. Induction on the number of vertices gives the desired bound.
- [Fibonacci](ProductSets/Fibonacci.lean) assigns each Fibonacci value to the larger factor in a representation. Lemma 3.1 makes this assignment injective, so the classification of Fibonacci squares in reference [2] is unnecessary. The equality examples use F₂ through Fₖ₊₁.
- [Dominant](ProductSets/Dominant.lean) uses Binet's formula and distances modulo the logarithm of the golden ratio. Starting at index 4, each distance exceeds the sum of the later distances in any finite selection. This yields a cut with one crossing edge.
