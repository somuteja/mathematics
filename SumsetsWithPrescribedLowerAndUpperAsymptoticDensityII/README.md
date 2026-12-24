# Sumsets with Prescribed Lower and Upper Asymptotic Densities II

This Lean 4 project formalizes Theorem 1 of the revised preprint by Georges Grekos, Ram Krishna Pandey and Sai Teja Somu. The [UDT article](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol19/no1/07_10-2478-udt-2024-0007.pdf) has DOI [10.2478/udt-2024-0007](https://doi.org/10.2478/udt-2024-0007).

[SumsetsII.lean](SumsetsII.lean) proves the full statement. For every **0 < a ≤ b < 1**, **h ≥ 0** and **k ≥ 2**, a single set A of natural numbers works for every finite nonempty B with max B − min B = h. The lower and upper densities of kA + B are a and b. The construction chooses A before B.

```lean
import SumsetsII

#check SumsetsII.theorem_1
#check SumsetsII.theorem_1_finset
#print axioms SumsetsII.theorem_1
```

The first statement uses `Set ℕ` and the second uses `Finset ℕ` with explicit extrema. Nonemptiness makes the minimum and maximum meaningful. Pointwise `k • A` allows repeated summands. The [density definitions](../SumsetsWithPrescribedLowerAndUpperAsymptoticDensity/Sumsets/Density.lean) use the paper's inclusive count through n divided by n, as verified by `Sumsets.inclusive`. Theorems using `Complements.HasDensity` imply equality of these two densities by `Sumsets.of_old` and `Sumsets.Density.pair`.

## Correction to Lemma 2.1

**The repair is straightforward, and Theorem 1 remains valid as stated.** Lemma 2.1 is false in its full generality, but the proof of Theorem 1 is free to choose p. Adding **h ≤ k(p−1)+1** to the lemma and choosing p sufficiently large preserves the paper’s construction and both density formulas.

The implication immediately before (2) on page 4 of the preprint can fail. Write w = k(p−1) and first subtract min B from each shift. The shifts 0 and h give integer residue intervals [0,w] and [h,h+w]. If h > w+1 they leave a gap. For B = {0,h} that gap occurs in **every period** and cannot be counted as a bounded error per block. [The published statement of Lemma 2.1](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol19/no1/07_10-2478-udt-2024-0007.pdf#page=2) also permits this case.

For k = 2, p = 1, q = 3, h = 2, α = 7, β = 3 and B = {0,2}, the construction uses only multiples of 3. Hence 2A + B misses every integer congruent to 1 modulo 3.

| Density | Formula in Lemma 2.1 | Proved value |
| --- | ---: | ---: |
| Lower | 5/6 | 5/9 |
| Upper | 35/36 | 35/54 |

[Lean proves the counterexample](SumsetsII/LemmaOne.lean) in `counterexample_densities` and refutes the unrestricted assertion in `lemma_2_1_as_printed_false`.

* `lemma_2_1_general` keeps the original hypotheses. It replaces the multiplier w+h+1 in both formulas by the cardinality of [0,w] + (B − min B). The assumption q ≥ w+h+1 ensures every such residue is less than q.
* `lemma_2_1` proves the printed formulas with the sufficient condition **h ≤ k(p−1)+1**. The two endpoint intervals then cover all residues from 0 through w+h.
* In [the strict case](SumsetsII/Strict.lean), Lean verifies that choosing p−1 ≥ h in either branch still allows a suitable q. This choice works for every admissible B because it depends only on the prescribed diameter h and the other parameters of Theorem 1. The equal-density case uses a separate construction and is unaffected by this correction.

## Proof correspondence

| Preprint | Lean proof |
| --- | --- |
| Subtract min B | [Normalize](SumsetsII/Normalize.lean) bounds the change of the count by the translation distance. [Limits](SumsetsII/Limits.lean) transfers both extremal limits. |
| Lemma 2.1, (1) and (2) | [Blocks](SumsetsII/Blocks.lean) groups sums by the largest block index, starting at n = 1. A fixed full period and full periods in the large block give overlapping quotient intervals by [Part I's cover lemma](../SumsetsWithPrescribedLowerAndUpperAsymptoticDensity/Sumsets/Sums.lean). |
| Lemma 2.1, exceptional points | [Periodic](SumsetsII/Periodic.lean) counts complete periods and bounds the last partial period. The discrepancy through block i is at most linear in i, which vanishes after division by αⁱ. The union of missing points has density zero. |
| Lemma 2.2 | [Cells](SumsetsII/Cells.lean) subtracts the shift, repeats a single index r exactly k−1 times in each trimmed cell and identifies the remainder. The lower bound (k−1){rθ} > jδ−ε gives the required remainder < δ. The stronger intermediate bound δ−2ε on page 6 does not follow. The proof includes k = 1 for use in Lemma 2.4. |
| Lemma 2.3 | [Intervals](SumsetsII/Intervals.lean) uses irrational rotation counts, inclusion-exclusion for finite unions and dilation by θ. The measure is Mathlib's real-valued Lebesgue measure. |
| Lemma 2.4, (3) and (4) | [Beatty](SumsetsII/Beatty.lean) proves the upper inclusion without a carry and applies Lemma 2.2 at the two extreme phases. [Margins](SumsetsII/Margins.lean) bounds the four families of discarded endpoints by 4kε in measure. Lemma 2.3 converts the remaining measure into density. |
| Lemma 2.5 and a = b | [Equal](SumsetsII/Equal.lean) takes an irrational number in the prescribed interval and solves for δ. For h = 0, outside Lemma 2.5, choose irrational 1 < θ < 1/a and δ = aθ/k. Lemma 2.4 still applies. |
| a < b | [Strict](SumsetsII/Strict.lean) chooses p and q, clears the denominator of γ = q/(k(p−1)+h+1) in α and β, and applies the corrected lemma. |

## Reproduction

Keep the three source directories side by side. The local dependencies are [Part I](../SumsetsWithPrescribedLowerAndUpperAsymptoticDensity/README.md) and [Additive Complements](../AdditiveComplementsOfGivenAsymptoticDensity/README.md). Both are included in this repository. Lean is pinned to 4.35.0 and Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`.

Run from the directory containing this README. The first command obtains compiled Mathlib dependencies on a fresh installation.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v SumsetsII Sumsets Complements
```

[Audit.lean](Audit.lean) checks transitive axiom dependencies of every declaration in the imported local modules. It rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`, including placeholders. It also prints the main statements and individual axiom reports. The final command replays the compiled modules through Lean's kernel.
