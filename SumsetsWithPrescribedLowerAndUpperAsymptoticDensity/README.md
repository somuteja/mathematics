# Sumsets with Prescribed Lower and Upper Asymptotic Densities

Lean 4 formalization of [Sumsets with Prescribed Lower and Upper Asymptotic Densities](https://doi.org/10.1007/s00009-022-02139-7) by Georges Grekos, Ram Krishna Pandey and Sai Teja Somu, published in the *Mediterranean Journal of Mathematics* **19**, Article 201 (2022).

Import [Sumsets](Sumsets.lean) to use both results. All names below are in the namespace `Sumsets`.

* [`theorem_1`](Sumsets/First.lean) gives a set A of natural numbers with lower and upper densities a and b for kA, for every k ≥ 2 and 0 ≤ a ≤ b ≤ 1.
* [`theorem_2`](Sumsets/Second.lean) gives one set A for each such a and b. For every finite nonempty set B of natural numbers, A + B has lower density a and upper density b. The existential quantifier for A precedes the universal quantifier for B.

With `open scoped Pointwise`, Mathlib's `k • A` sums k copies of the set and permits repetitions. [Density.lean](Sumsets/Density.lean) defines the two densities using the liminf and limsup of the inclusive count through n divided by n. The theorem `inclusive` states the exact finite-cardinality formula. Internally, `C S n` counts elements in [0,n), and `pair_of` transfers bounds and arbitrarily late witnesses to the inclusive convention.

## Verification

The project pins Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Lake uses the sibling project [../AdditiveComplementsOfGivenAsymptoticDensity](../AdditiveComplementsOfGivenAsymptoticDensity/README.md). Run these commands from the directory containing this README. The cache command is for a fresh installation.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v Sumsets Complements
```

[Audit.lean](Audit.lean) traverses every declaration in the imported Sumsets and Complements modules, including auxiliary declarations. It fails on any transitive axiom dependency outside `propext`, `Classical.choice`, and `Quot.sound`. It also prints the main statements and axiom lists for both examples, all three lemmas, the sparse-set input, and both theorems. The last command replays the compiled modules through Lean's kernel.

## Proof correspondence

| Result | Lean results and files |
| --- | --- |
| Examples 1 and 2 | [`example_1`, `example_2`, `formula`](Sumsets/LemmaOne.lean), [period counts](Sumsets/Periodic.lean), [geometric sums](Sumsets/Geometric.lean), [extrema between endpoints](Sumsets/Blocks.lean) |
| Lemma 1 | [`outer`, `box_add`, `cover`](Sumsets/Sums.lean), [`full_periods`, `lemma_1`](Sumsets/LemmaOne.lean) |
| Lemma 2 | [`broad`, `lemma_2`](Sumsets/LemmaTwo.lean) |
| Input cited in Lemma 3 | [`thin_zero`](Sumsets/Grid.lean), [`sparse`](Sumsets/Sparse.lean) |
| Lemma 3 | [`mixed`, `changed`, `shift_estimate`, `edit_limits`](Sumsets/Edits.lean), [`alternate`, `lemma_3`](Sumsets/LemmaThree.lean) |
| Theorem 1 | [`parameters`, `interior`](Sumsets/Interior.lean), [case split](Sumsets/First.lean) |
| Theorem 2 | [finite shifts and geometric blocks](Sumsets/Translates.lean), [endpoint limits](Sumsets/Fast.lean), [boundary cases](Sumsets/Boundary.lean), [equal densities](Sumsets/Equal.lean), [case split](Sumsets/Second.lean) |

### Counting geometric blocks and k-fold sums

The proof counts complete periods and bounds the error from the last partial period. The structure `Flow` records the resulting estimate on every initial part of a block and the bound on the count in the following gap. The error after i blocks is at most linear in i. Division by αⁱ makes it tend to zero. The limits at the two ends and the estimates between them give the densities. Example 2 uses the natural restrictions q > 0 and 0 ≤ p ≤ q.

For the residue blocks, the largest block index n in a representation gives the upper endpoint kβαⁿ. To handle incomplete periods at either end, the Lean proof takes full periods with quotients from l to r and fixes one earlier full period with quotient s. For i large summands and k−i anchor summands the quotient interval is [il+(k−i)s, ir+(k−i)s]. For large n, 2l ≤ r and s ≤ l, so these intervals overlap. Any full anchor period suffices. The proof bounds the two lost boundary strips uniformly, giving the paper's bounded error per block.

Lemma 2 uses the two cutoffs 2^((n+1)²) and kn·2^(n²) with half-open counts. The upper-density lower bound counts the entire interval in kB.

### Sparse input and alternating intervals

For each 0 < a < 1, the proof needs a set A with d((k−1)A) = 0 and d(kA) = a. The Lean project proves this result of Bienvenu and Hennecart independently. At scale q = 2ᵐ, each grid point carries one base-q digit, a common offset, and an adjustment of at most km. At most Oₖ(m²2ᵐ) candidates occur below the next scale. This gives zero density for (k−1)A. Restricting to fractional parts of n√2 below a/k bounds kA from above. Bounded phase adjustments represent every sufficiently large integer whose phase is in a fixed closed subinterval of (0,a). The rotation counts then give density a.

For Lemma 3, we retain alternating intervals of A in the first construction and adjoin alternating intervals to A in the second. Since 0 belongs to A, shorter sums can be padded to k−1 terms. The mixed sums are covered by finitely many translates of (k−1)A. Taking the cutoff sufficiently large after each fixed finite change gives the required error bound. The recursive cutoffs grow by more than a factor i+1 and use error 1/(i+1). This also accounts for sums of terms from earlier intervals across a gap.

### Final case splits

For equal densities in Theorem 1, the proof applies the cited [`Complements.Paper.theorem_1_3`](../AdditiveComplementsOfGivenAsymptoticDensity/Complements/Paper.lean) at j = k. For strict interior densities, `parameters` makes the paper's choice of p and q with t = p−1. The formulas for α and β clear the common denominator in γ.

Theorem 2 uses geometric blocks, the blocks ending at 2^(n²), their complements, the powers of two, and the full set of naturals in the respective cases. Every finite shift set affects only a bounded strip at each endpoint, with width at most max B.

For 0 < a = b < 1, [Equal.lean](Sumsets/Equal.lean) uses the first ⌊a(2i+1)⌋ integers in [i²,(i+1)²) for each i ≥ 1. The total error from rounding and finite shifts through i² grows at most linearly in i for each fixed B. Dividing by i² makes the error tend to zero.
