# On Some Results on Practical Numbers

Lean 4 formalization of [Sai Teja Somu, Ting Hon Stanford Li and Andrzej Kukla, *Integers* 23 (2023), A68](https://math.colgate.edu/~integers/x68/x68.pdf). All numbered results of Sections 2 and 3 are proved. Section 4 asks about higher degrees and makes no theorem claim.

## Build and check

The toolchain is Lean 4.35.0. The Lake manifest pins mathlib and its dependencies. In a fresh checkout with Elan installed, run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command is optional if the mathlib cache is already available. The audit checks the transitive axiom dependencies of every declaration in the imported project modules. It fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. It also prints the main statements and the axiom sets of the named results. Finite computations use kernel-checked proofs.

To use the results in Lean, import `Results` and open the namespace `Practical`.

## Guide to the proofs

| Paper | Declaration | Source |
| --- | --- | --- |
| Definition and Stewart's criterion | `IsPractical`, `stewart_sierpinski` | [Stewart](Results/Stewart.lean) |
| Multiplication property | `IsPractical.mul` | [Multiplication](Results/Multiplication.lean) |
| Hensel's lemma | `hensel_step` | [Hensel](Results/Hensel.lean) |
| Lemma 2.1 | `lemma_2_1` | [Roots](Results/Roots.lean) |
| Lemma 2.2 | `lemma_2_2`, `lemma_2_2_tendsto` | [Splitting](Results/Splitting.lean), [Progression](Results/Progression.lean) |
| Theorem 2.3 | `theorem_2_3`, `quadratic_criterion` | [Initial](Results/Initial.lean), [CRT](Results/CRT.lean), [Quadratic](Results/Quadratic.lean) |
| Lemma 2.4 | `lemma_2_4` | [Roots](Results/Roots.lean) |
| Corollary 2.5 | `corollary_2_5` | [Quadratic](Results/Quadratic.lean) |
| Lemmas 3.1 and 3.2 | `lemma_3_1`, `lemma_3_2` | [Squares](Results/Squares.lean) |
| Theorem 3.3 | `theorem_3_3` | [Squares](Results/Squares.lean), [Obstructions](Results/Obstructions.lean), [Representations](Results/Representations.lean) |

The project includes the relevant parts of the proofs in the neighboring project's `Practical/Core.lean` and `Practical/Order.lean`, adapted in `Results/Stewart.lean`. The build has no dependency on that project. Practicality means positivity and representability of every integer from 1 through the number as a sum over a finite subset of its divisors.

## Section 2

`Q a b c n` is the quadratic value. The set `practicalValues` counts distinct values at positive inputs. `Root f d` uses a positive representative. `AllPowers f p` expresses that the exponent supremum is infinite. The natural number `mq f p` is used only where the set of exponents is bounded. `First f r` uses the prime itself for the paper's indexed prime. `initial f r` is the product of all maximal prime powers below that prime, multiplied by the prime once.

* **Lemma 2.1.** The zero-discriminant case solves a linear congruence and completes the square. Otherwise write d for the absolute discriminant. A prime factor of acd² + bd + 1 divides q(cd) and avoids d. This specializes Schur's argument. Induction using Hensel's lemma lifts the simple root through every power. Lemma 2.4 uses the same induction at 2 starting with 1.
* **Lemma 2.2.** The paper invokes an estimate from the prime ideal theorem. Here quadratic reciprocity supplies a progression of primes splitting the quadratic. For nonzero discriminant Δ, primes congruent to 1 modulo 4|Δ| suffice after discarding small primes. For Δ = 0 all sufficiently large primes work. The reciprocal sum in the progression diverges by the pole estimate in mathlib's proof of Dirichlet's theorem. Indeed, after multiplying the series at 1 + t by t, convergence of the reciprocal sum would give limit zero by dominated convergence, contradicting the positive residue. The proof gives both unbounded finite tail products and divergence to infinity in increasing prime order, with signed integer coefficients.
* **Theorem 2.3.** For necessity, a large practical value bounds the gap at each prime of the test number. Its smaller prime powers divide the corresponding part of the test number. For sufficiency, enlarge the distinguished prime power, append the auxiliary primes from Lemma 2.2 and apply CRT. The representative lies in [1,D]. The divisor sum estimate gives q(n) ≤ Dσ(D), so the multiplication property applies to the quotient. The construction exceeds any prescribed bound.

## Section 3

The reflection step in Lemma 3.2 also works at the first induction step. For Theorem 3.3, the integer logarithm function `Nat.log 4 n` computes the floor of the base-4 logarithm, equivalent to the paper's choice. `positive_square` proves the positive-square version for n > 1. The combined statement includes 1 = 0² + 1.

**Repair to the nonrepresentation argument.** The published congruences can leave a practical summand that is a small power of two. For example, (12u + 3)² + 2 lies in the stated progression 24n + 11 for every positive u, and 2 is practical. The proof retains the seven residue classes and takes a subprogression in each with the additional constraint m ≡ 16 modulo 19. The original small-divisor exclusions force any practical summand to divide 8. None of 16 − 1, 16 − 2, 16 − 4 and 16 − 8 is a square modulo 19. Lean verifies the finite residue tests and the explicit unbounded progressions. The statement of Theorem 3.3 is unchanged.
