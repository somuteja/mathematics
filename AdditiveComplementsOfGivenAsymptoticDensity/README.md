# Additive complements for a given asymptotic density

Lean 4 proofs of the results in [Faisant, Grekos, Pandey and Somu, arXiv:1809.07584v2](https://arxiv.org/pdf/1809.07584). The entry point is [Complements.lean](Complements.lean). The proofs following the paper are in [Complements/Paper.lean](Complements/Paper.lean). The original alternative proofs remain available. All names below are relative to `Complements`.

## What is proved

* **Theorem 1.2** gives a set A with d(A + B) = α for every nonempty finite B ⊆ ℕ and 0 ≤ α ≤ 1. The printed statement needs a qualification. If B is empty then A + B is empty for every A. The theorem `finite_complement_iff` covers every finite B and proves that a solution exists exactly when B is nonempty or α = 0.
* **Theorem 1.3** gives one A with d(jA) = jα/k for all 1 ≤ j ≤ k, for every integer k ≥ 2 and 0 ≤ α ≤ 1. The endpoint α = 1 is included. The paper's suggestion A = ℕ at this endpoint gives d(kA) = 1 but fails at j = 1. The proof below gives the simultaneous conclusion at both endpoints.
* `prescribed_order` and `self_complement` give the conclusions d(kA) = α and d(A + A) = α explicitly.

The proofs use Mathlib's pointwise addition of sets of naturals. With `open scoped Pointwise`, the expression `j • A` is the sum of j copies of A, allowing repetitions. The limiting variable in Definition 1.1 is real. The counting interval starts at 1 even when the set contains 0.

## Verification

The project pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. With Lean and Lake installed, run the following commands from the project directory. The first command fetches precompiled dependencies on a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v Complements
```

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of all declarations in the imported project modules. It fails if it finds any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, including `sorryAx`. It also prints the main statements and axiom reports. The last command replays the compiled project modules through Lean's kernel.

## Correspondence with the paper

| Paper | Lean | Source |
| --- | --- | --- |
| Definition 1.1 | `count`, `count_eq_card`, `HasDensity` | [Density](Complements/Density.lean) |
| Lower and upper densities, Lemma 2.1 | `lowerDensity`, `upperDensity`, `lemma_2_1` | [Extrema](Complements/Extrema.lean) |
| Property (i) | `property_i`, `HasDensity.dilate` | [Dilation](Complements/Dilation.lean) |
| Distribution on initial intervals | `density_at_phase`, `density_window` | [Rotation](Complements/Rotation.lean) |
| Property (ii), Corollary 2.2 | `property_ii`, `corollary_2_2` | [Intervals](Complements/Intervals.lean) |
| Lemma 3.1, Property (iii) | `lemma_3_1`, `property_iii` | [Translation](Complements/Translation.lean) |
| Theorem 1.2 | `theorem_1_2`, `finite_complement_iff` | [Finite](Complements/Finite.lean) |
| Theorem 1.3 and consequences | `theorem_1_3`, `prescribed_order`, `self_complement` | [Iterated](Complements/Iterated.lean) |

In Lemma 2.1, Lean's index n starts at zero, so `a n` denotes the paper's (n+1)-st element. For intervals the hypotheses Ioo(a,b) ⊆ I ⊆ Icc(a,b) allow any choice of endpoints. Section 5 poses open questions and is outside the theorem statements.

## Proofs following the paper

The two entry points are `Complements.Paper.theorem_1_2` and `Complements.Paper.theorem_1_3`. The statements keep the same hypotheses and conclusions as the alternative proofs. The following results also identify the witnesses directly.

| Paper | Lean | Source |
| --- | --- | --- |
| Lemma 3.1, truncating the shifted set | `Paper.shift_back` | [Greedy](Complements/Paper/Greedy.lean) |
| Formulas (1) and (2) | `Paper.greedy_test`, `Paper.successive_minimum` | [Greedy](Complements/Paper/Greedy.lean) |
| Failed choices and the density bounds | `Paper.rejection`, `Paper.greedy_fits`, `Paper.greedy_lower`, `Paper.greedy_density` | [Greedy](Complements/Paper/Greedy.lean) |
| Case A, sumsets of residues and periodic density | `Paper.H_sumset`, `Paper.periodic_sumset`, `Paper.rational_case` | [Periodic](Complements/Paper/Periodic.lean) |
| Case B, upper inclusion (8) | `Paper.beatty_upper` | [Beatty](Complements/Paper/Beatty.lean) |
| Equations (9)–(16) and the lower inclusion | `Paper.cell_index`, `Paper.beatty_remainder`, `Paper.beatty_lower`, `Paper.irrational_case` | [Beatty](Complements/Paper/Beatty.lean) |
| Powers of two at α = 0 | `Paper.density_powers_add`, `Paper.density_powers` | [Zero](Complements/Paper/Zero.lean) |
| Case splits and scaling m/n | `Paper.theorem_1_2`, `Paper.rational_parameters`, `Paper.theorem_1_3` | [Paper](Complements/Paper.lean) |

**Section 3.** The Lean recursion tests candidates in increasing order. It accepts n exactly when adjoining n preserves all the prefix inequalities. For every cutoff c, `successive_minimum` identifies the next accepted integer as the least admissible candidate for the set of previously accepted integers below c. The first choice uses c = 0. Each subsequent choice uses c = aₘ + 1. The test includes all positive counting arguments. Smaller arguments have already passed and cannot change.

For min B = 0 and max B = M, a rejected n has a witness q between n and n + M. Comparing the tentative count through q with the true count through n − 1 bounds the shortfall by M + 1. Along a block of accepted integers the shortfall cannot increase. This induction gives αN − (M + 1) ≤ (A + B)(N) ≤ αN directly and shortens the paper’s contradiction argument. The general case uses the paper's back-shift and discards negative elements.

**Section 4, rational case.** For 0 < α = m/n < 1, scale the fraction to make m ≥ 3. The witness is nkℕ + H with H = {0,…,m−2,m}. The proof establishes jH = {0,…,jm−2,jm} and counts the representatives in one period, using nk for the residue zero. An incomplete final period contributes a bounded error.

**Section 4, irrational case.** For θ = 1/α the witness consists of the terms ⌊θn⌋ with n positive and frac(nθ) < 1/k. The proof uses Corollary 2.2 and the paper's partition of the trimmed interval into j equal cells. Here δ = ε/2. A single index per cell supplies j−1 identical summands. The integer and fractional parts of the remaining term follow from uniqueness of the decomposition. A finite maximum over the cells gives the threshold for the lower inclusion.

**Endpoints.** The proofs use the paper's powers of two at α = 0, including the estimate for any fixed number of summands and finite shifts. For α = 1, Theorem 1.2 uses ℕ. Theorem 1.3 uses the irrational rotation below to satisfy all j simultaneously.

## Alternative proofs of the two existence theorems

For finite B, include n in A precisely when the number of positive elements of A + B below n is less than αn. Only earlier choices enter this test. If every b in B is at most M, the resulting count through N differs from αN by at most M + 1.

For the simultaneous result, put t = α/k and take A = {n ∈ ℕ | frac(n√2) < t}. First, for any θ and δ = frac(mθ), the discrepancy of the count of phases below δ is bounded by m. The indicator identity in `crossing` makes the sum telescope. Density of the irrational orbit on the unit circle then gives the density for every threshold.

Every j-fold sum has phase below jt. Conversely, choose δ = frac(m√2) just below t. Every n ≥ jm with phase below jδ belongs to jA. Subtract m whenever the phase is at least δ, and use zeros to fill the remaining places once the phase is below δ. This gives lower bounds approaching jt. When t = 0 the set is empty and the same density argument applies.
