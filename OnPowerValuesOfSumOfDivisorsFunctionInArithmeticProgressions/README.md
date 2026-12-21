# On power values of sum of divisors function in arithmetic progressions

Sai Teja Somu and Vidyanshu Mishra, *Indian Journal of Pure and Applied Mathematics* **55** (2024), 335–340. [Journal article](https://doi.org/10.1007/s13226-023-00367-5) · [arXiv:2201.06939v2](https://arxiv.org/abs/2201.06939v2) · [Source PDF](https://arxiv.org/pdf/2201.06939v2)

The Lean statements follow the numbering of the arXiv version. [Theorems.lean](SigmaPowers/Theorems.lean) contains Theorem 1, Corollary 1, Theorem 2 and the stronger one-witness result. Both main theorems are unconditional. Their hypotheses contain only the arithmetic assumptions. The five questions in Section 3 are stated as propositions.

## Checking the proofs

The two Lake projects are independent. The main project uses Lean 4.38.0-rc1 and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/cb243b0c74016b297981504d752af9e54cb37fe4). The standalone proof of Lemma 1 uses Lean 4.33.1, matching [Jonas Whidden’s formalization of Bombieri–Vinogradov](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac). Each directory has its own toolchain and pinned manifest. No theorem is transferred between Lean versions.

With Elan installed, run the following from the directory of this README. On a new machine the first two commands populate the Mathlib caches. The build also compiles further dependencies, which may take considerable time and disk space.

```sh
lake exe cache get
(cd ShiftedPrimes && lake exe cache get)
./check-all.sh
```

To check just the main results run `./verify.sh`. For just Lemma 1 run `(cd ShiftedPrimes && ./verify.sh)`. Each script builds the library and checks every project declaration against the allowed transitive axioms `propext`, `Classical.choice`, and `Quot.sound`. The audit fails on any other axiom, including `sorryAx`. The scripts also print theorem signatures for an independent check of the hypotheses.

| Project | Audit | Recorded verification |
| --- | --- | --- |
| [SigmaPowers](SigmaPowers.lean) | [114 declarations](Audit.lean) | [27 public results exported with dependencies and replayed by Lake’s kernel checker](Verification.txt) |
| [ShiftedPrimes](ShiftedPrimes/ShiftedPrimes.lean) | [42 declarations](ShiftedPrimes/Audit.lean) | [Four modules replayed with leanchecker](ShiftedPrimes/Verification.txt) |

The second verification log includes style warnings from the upstream PrimeNumberTheoremAnd package. Its audit and kernel checks passed. A further replay of the full imported environment into an empty kernel also passed. To repeat it, run `(cd ShiftedPrimes && lake env leanchecker --fresh -v ShiftedPrimes)`.

## Correspondence with the paper

| Paper | Lean result | Scope |
| --- | --- | --- |
| Lemma 1 | [ShiftedPrimes.lemma1](ShiftedPrimes/ShiftedPrimes.lean) | Every real α > 1/2. A single positive γ works for all moduli, with the lower cutoff uniform in the reduced residue b for each fixed a. |
| Lemma 2 | [SigmaPowers.lemma2](SigmaPowers/Subgroup.lean) | Finite abelian groups, exactly the setting needed by Lemma 3. The parameter L can be any positive common multiple of the element orders, in particular their maximum for a finite abelian group. No noncommutative version is asserted. |
| Lemma 3 | [SigmaPowers.lemma3](SigmaPowers/Explicit.lean) | The ceiling is 5(kt)²D log(3ktD) rounded up, where D = #S Ω(k) + Ω(t). Every member of A is positive and supported on S. Extra coordinates in S are allowed. |
| Lemma 4 | [SigmaPowers.lemma4](SigmaPowers/Theorems.lean) | For all sufficiently large real x there is a squarefree n > x/2 satisfying the conclusion, and every prime factor also lies in the original progression. |
| Theorem 1 | [theorem1 and theorem1_progression](SigmaPowers/Theorems.lean) | Infinitely many positive integers in the given residue class and infinitely many positive progression indices. |
| Corollary 1 | [corollary1](SigmaPowers/Theorems.lean) | Residue 1 for every positive modulus. |
| Theorem 2 | [infinite_of_one and theorem2](SigmaPowers/Theorems.lean) | The dichotomy for every a ≥ 1, b ≥ 0 and k ≥ 2, without any coprimality restriction. |
| Section 3 | [Questions.lean](SigmaPowers/Questions.lean) | Q1–Q5, the two implications in the text, and a kernel check of the first row of Table 1. |

[SigmaPower k n](SigmaPowers/Products.lean) means that the sum of **all positive divisors** of n equals yᵏ for some positive natural y. All infinitude statements exclude index zero. The multiplicative order is `orderOf (b : ZMod a)`, whose positivity follows from Euler’s theorem under the coprimality hypothesis, including a = 1. The cutoff in Lemma 4 is for fixed a, b and k. It need not be uniform in k.

## Proof guide

**Lemma 1.** Choose 1/3 < u < v < θ < 1/2 with u + α > 1. [Incidence.lean](ShiftedPrimes/ShiftedPrimes/Incidence.lean) counts prime divisors q of p+1 in (xᵘ, xᵛ]. Three would have product greater than x+1. Both q and the complementary factor are eventually at most xᵅ. The strict inequalities leave room for the endpoint p = x. [Estimates.lean](ShiftedPrimes/ShiftedPrimes/Estimates.lean) uses the prime number theorem and Mertens’ first theorem. [Average.lean](ShiftedPrimes/ShiftedPrimes/Average.lean) bounds the sum of errors over the distinct moduli aq once at each endpoint. This yields γ = (v−u)/32.

**Explicit group bound.** [Generators.lean](SigmaPowers/Generators.lean) chooses a subgroup maximizing the number of available terms minus a multiple of Ω of the subgroup order. It then constructs a generating set of small total cost. [Mass.lean](SigmaPowers/Mass.lean) uses the tangent inequality for the exponential to bound the sum over characters by the corresponding sum for the generators. [Subgroup.lean](SigmaPowers/Subgroup.lean) proves that the trivial character dominates, so every target in the chosen subgroup occurs. For t = 1 the desired vector is zero. [Explicit.lean](SigmaPowers/Explicit.lean) handles that case separately to ensure a nonempty subset.

**Main proof.** The two main theorems have a second route that avoids any dependence on the separate project. For fixed k and t, [Counting.lean](SigmaPowers/Counting.lean) and [Selection.lean](SigmaPowers/Selection.lean) prove a linear sufficient bound C(k,t)(#S + 1). The proof uses the character elimination argument of Alford, Granville and Pomerance, *There are infinitely many Carmichael numbers*, Theorem 1.1. A short remainder can be removed from each subset to leave a zero sum. This gives a lower bound for the number of zero sums. Fourier inversion in the length coordinate then forces the required length modulo t.

[Primes.lean](SigmaPowers/Primes.lean) chooses an auxiliary modulus M coprime to a with M/φ(M) arbitrarily large. It imposes the additional condition M ∣ p+1. All prime factors of p+1 are eventually at most 2x/M. The prime number theorem in fixed progressions supplies enough primes in (x/2,x] to apply the linear bound. Multiplicativity of σ gives Lemma 4. For Theorem 2, starting from a witness m, use Corollary 1 modulo am. Each multiplier is then automatically coprime to m.

## Section 3 and Table 1

The counting function uses n ≡ b modulo a, following the questions and table. The definition preceding Q2 in the linked preprint interchanges a and b. Ratios take values in the extended nonnegative reals. Q5 uses nonzero polynomials over ℕ to keep the arguments of σ positive.

With the paper’s convention n ≥ 1, Lean proves `table_first_row` by kernel reduction. At x = 100 the two sets are {70} and {1, 22}, so the counts are 1 and 2. The arXiv version reports 2 and 2. The discrepancy has no role in the proofs.

| x | Printed N₀ | Recomputed N₀ | N₁ in both | Recomputed ratio |
| ---: | ---: | ---: | ---: | ---: |
| 100 | 2 | 1 | 2 | 0.5000 |
| 1,000 | 16 | 15 | 5 | 3.0000 |
| 10,000 | 68 | 67 | 28 | 2.3929 |
| 100,000 | 307 | 306 | 147 | 2.0816 |
| 1,000,000 | 1,508 | 1,507 | 748 | 2.0147 |
| 10,000,000 | 7,562 | 7,561 | 3,811 | 1.9840 |
| 100,000,000 | 37,652 | 37,651 | 18,882 | 1.9940 |

The six larger rows are numerical checks outside Lean. [Table.cpp](Table.cpp) reproduces [Table.csv](Table.csv) by sieving prime factorizations in blocks. No Lean proof relies on this computation. At x = 1,000,000 the printed ratio 2.1299… also differs from 1,508 / 748 = 2.0160… even with the printed counts.

```sh
c++ -O2 -std=c++17 Table.cpp -o check-table
./check-table
```
