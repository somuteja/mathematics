# Bounded clusters of practical numbers

Lean 4 formalization of "An Explicit Construction of Bounded Clusters of Practical Numbers" (See https://www.alphaxiv.org/pdf/2612.bounded-clusters-practical-numbers, https://hexagonmath.org/pdf/2612.05685v1).

The main result is [`Practical.main`](Practical/Clusters.lean). For every positive integer `r`, infinitely many natural numbers `x` give closed intervals `[x, x + c (r-1)]` containing at least `r` distinct practical numbers. For each positive `k`, the liminf of the gaps `P (j+k) - P j` is at most `c k`, where `c 0 = 0` and `c (i+1) = 4 * 3 ^ c i`.

## Verification

The project pins Lean 4.35.0 in `lean-toolchain` and Mathlib in `lake-manifest.json`. From the project directory, run the following commands.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v Practical
```

On a fresh checkout, `lake exe cache get` before the build can fetch precompiled Mathlib files.

[Audit.lean](Audit.lean) checks the axiom dependencies of all project declarations and fails on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. This includes checking for `sorryAx`. The final command replays the compiled project declarations through Lean’s kernel using the imported environments.

## Correspondence with the paper

All names below are in the `Practical` namespace except for `Nat.sum_totient`, which is in Mathlib.

| Paper statement | Lean declarations | File |
| --- | --- | --- |
| Definition of practical numbers, divisor sum and preceding prime powers | `IsPractical`, `sigma`, `prior_eq_prod` | [Core](Practical/Core.lean) |
| Definition 2.2 and the largest-prime removal step | `B`, `B_iff`, `B.remove_largest` | [Core](Practical/Core.lean) |
| Lemma 2.3, absorption | `B.absorb`, `B.mul_le`, `B.mul_pow` | [Core](Practical/Core.lean) |
| Theorem 2.1, Stewart–Sierpiński, and its consequence for B | `Criterion`, `stewart_sierpinski`, `B.practical` | [Order](Practical/Order.lean) |
| Totient sum and Lemma 2.4, strong divisor order | `Nat.sum_totient`, `B.totient_order`, `strong_order` | [Order](Practical/Order.lean) |
| Lemma 2.5, cyclotomic identities and Möbius inversion | `cyclotomic_factor`, `cyclotomic_inversion`, `phi_moebius` | [Cyclotomic](Practical/Cyclotomic.lean) |
| Lemma 2.6, cyclotomic bounds | `ratio_product`, `ratio_bounds`, `Q_cast`, `cyclotomic_bound` | [Cyclotomic](Practical/Cyclotomic.lean) |
| Lemma 2.7, prime lifting | `E_layer`, `layer_lower`, `absorb_layer`, `odd_lifting` | [Lifting](Practical/Lifting.lean) |
| Lemma 2.8, closure under E | `E_double`, `B.E_mem` | [Lifting](Practical/Lifting.lean) |
| Recurrence and practical differences | `c_one`, `c_two`, `c_strictMono`, `difference_mem`, `difference_practical` | [Clusters](Practical/Clusters.lean) |
| Fixed offsets and infinitely many intervals | `offsets_card`, `translate`, `endpoints_tendsto`, `infinitely_many_translates`, `intervals` | [Clusters](Practical/Clusters.lean) |
| Enumeration and gap bound | `P_strictMono`, `P_practical`, `P_surjective`, `startIndex_tendsto`, `cluster_index`, `frequently_small_gaps` | [Clusters](Practical/Clusters.lean) |
| Theorem 1.1 | `main`, `gap_liminf`, `gap_liminf_real` | [Clusters](Practical/Clusters.lean) |

## Conventions and proof details

- A finite set of divisors encodes a sum of distinct positive divisors. `IsPractical` requires positivity and representation of each integer from 1 through the number itself.
- `Ordered` records the insertion of one fresh divisor at a time. The two choices of weight and allowance give the subset-sum and totient arguments. `strong_order` extracts a list beginning with 1 and 2.
- `Q n` is the natural number obtained from the integer evaluation of the cyclotomic polynomial at 3. `Q_cast` proves equality with its real evaluation. The bound uses a finite geometric sum.
- `odd_lifting` uses the old exponent `v` and proves the step to `v+1`. The closure proof strips the largest prime power, then iterates the lifting or doubling step.
- The increasing sequence `P` starts at `P 0 = 1`. The main statement uses extended natural numbers so that infinity is explicit. The real-valued liminf bound is also proved.
- The formalization covers the numbered statements and the construction. The introduction’s independent historical results on counting functions, additive representations, and prime gaps are background references and are not used as assumptions.
