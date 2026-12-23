# On Sums of Practical Numbers and Polygonal Numbers

Lean 4 formalization of the [paper by Sai Teja Somu and Duc Van Khanh Tran](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf), *Journal of Integer Sequences* 27 (2024), Article 24.5.1.

## Build and audit

With Elan installed, run the following in the directory containing `lakefile.toml`. The project pins Lean 4.35.0 and the mathlib revision. The cache command can be skipped when the dependencies are already built.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit checks the transitive axiom dependencies of every declaration in the project modules, including auxiliary proofs. It fails if any dependency falls outside `propext`, `Classical.choice` and `Quot.sound`. It also prints the main statements and the axiom sets of the numbered results.

To use the proofs in another Lean file, import the library and open its namespace.

```lean
import Polygonal
open Practical

#check theorem_1
#check theorem_2
#check proposition_12a
#check proposition_12b
```

## Correspondence with the paper

| Result | Lean declaration | File |
| --- | --- | --- |
| Practical numbers and Stewart–Sierpiński | `IsPractical`, `sigma`, `stewart_sierpinski` | [Stewart](Polygonal/Stewart.lean) |
| Multiplication property | `IsPractical.mul` | [Multiplication](Polygonal/Multiplication.lean) |
| Theorem 1 and Lemmas 3–5 | `theorem_1`, `lemma_3`, `lemma_4`, `lemma_5` | [Triangular](Polygonal/Triangular.lean) |
| Polygonal numbers and Lemma 7 | `polygon`, `polygon_three`, `OneSum`, `TwoSum`, `lemma_7` | [Basic](Polygonal/Basic.lean) |
| Lemmas 6, 8 and 9 | `lemma_6`, `lemma_8`, `lemma_9` | [Local](Polygonal/Local.lean) |
| Chinese remainder step | `local_primorial`, `LocalSum.short` | [CRT](Polygonal/CRT.lean) |
| Initial product and divisor sums | `practical_scale`, `large_primorial`, `sigma_scale` | [Primorial](Polygonal/Primorial.lean) |
| Lemma 10 and Theorem 2 | `lemma_10`, `theorem_2_positive`, `theorem_2` | [Eventual](Polygonal/Eventual.lean) |
| Lemma 11 and Proposition 12 | `lemma_11`, `proposition_12a`, `infinitely_many_orders`, `exceptions_finite`, `lower_bound_E`, `proposition_12b` | [Exceptions](Polygonal/Exceptions.lean) |
| Section 5 counterexamples | `twenty_three_not_twoSum`, `eleven_not_twoSum` | [Exceptions](Polygonal/Exceptions.lean) |

All natural numbers in Lean include zero. Positivity is explicit where required. A practical number is positive and every integer from one through it is the sum of a subset of its positive divisors. The empty index case gives both triangular and polygonal value zero. Theorem 2 also holds with positive indices.

## Proof notes

* **Theorem 1** uses the same exponent, written as the integer logarithm of `8*n+1` to base four. The proof reflects a square root modulo powers of two, bounds the quotient and applies Lemma 4. The Stewart–Sierpiński and multiplication proofs and the power-of-two lemmas are adapted from the workspace project for reference [8], *On Some Results on Practical Numbers*. Their source is included here.
* **Lemmas 6–9** use the intersection of quadratic images over a finite field, the parity classes modulo four, the lift obtained by adding a multiple of a prime power to the second coordinate, and completion of the square.
* **Theorem 2** uses the least suitable prime and the initial product of primes through a cutoff. The cutoff is the largest allowed prime value, so the product is mathlib's `primorial r`. The explicit constant in Lemma 10 is `(s-2)*(2*p)^2`. The identity σ(m)/m = ∑_{d∣m} 1/d gives monotonicity under divisibility and bounds the primorial ratio below by the sum of reciprocal primes. The proof takes the last scale below the target, combines the local solutions with the extra factor of two in the period, and applies Lemma 4 to the positive remainder.
* **Proposition 12(a)** uses the negative linear term in the definition from Section 2. The plus sign on page 9 is inconsistent with that definition. The omitted residues are 11 and 2 modulo 12 for the two cases respectively. For any cutoff, the proof compares 2T+1 terms of the progression below T² with at most T terms of each translate.
* **Proposition 12(b)** uses the paper's reduction below s to three translates of the practical numbers. For the stated limit, an elementary argument suffices in place of the cited counting theorem. An integer congruent to 11 modulo 12 has two odd candidates for the practical summand, both greater than one. The remaining candidate is 10 modulo 12 and fails Lemma 11. This proves E(s) ≥ ⌊s/12⌋. Theorem 2 ensures the exceptional set is finite before its cardinality is used.
* **Section 5** records `Conjecture13` and `Conjecture14` as propositions. Neither is assumed or claimed as a theorem. The two explicit counterexamples are proved. The computational survey through the paper's cutoff of 10⁸ is outside this proof development.
