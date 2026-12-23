# On unavoidable obstructions in Gaussian walks

Lean 4 formalization of the [paper by Sai Teja Somu and Ram Krishna Pandey](https://doi.org/10.5281/zenodo.10629962), *Integers* **16** (2016), #A87. Import `GaussianWalks` and open the namespace `GaussianWalks`.

## Main theorem

[**`unavoidable_iff`**](GaussianWalks/Sequence.lean) states Theorem 2.1 directly for sequences of pairs of integers. Each consecutive pair has squared Euclidean distance one. A positive integer occurs when two entries at the same height differ by that integer in their first coordinate. The indices may be in either time order.

For positive integers $n,d$, put $k=\lfloor(n+\lfloor d/2\rfloor)/d\rfloor$ and $r=n-kd$. Then $-d\le 2r<d$, so ties give the negative remainder. Every walk containing $n$ contains $d$ exactly when $|r|+1\le k$. The declarations `theorem_2_1` and `infinite_iff` give the set and infinite-sequence versions.

The proof of the divisor obstruction is included. A shortest subwalk realizing a positive multiple of $d$ can be cut at a lowest point. Translating one piece and rejoining gives a walk in a half-plane. If the multiple exceeds one, the endpoints interlace with those of its translate by $d$. A discrete signed crossing count forces an intersection. For the converse, both zigzags are described by four types of segments. At each height there is at most one point in each residue class modulo $d$.

## Counting unavoidable distances

Let $A_n$ be the set of unavoidable positive distances for $n$. For $n\ge 1$, put $u=(n+1)/(\sqrt{2n}+1)$ and $b=\lceil u\rceil-1$. Write $D$ for the number of divisors of $n$ from $1$ through $b$. The [formalization of Theorem 2.6](GaussianWalks/Formula.lean) gives

$$
|A_n|=\lfloor\sqrt{2n}\rfloor+2b-D+\theta(n),\qquad 0\le\theta(n)\le2.
$$

Two small adjustments to the printed formula follow the counting argument in the paper. The cutoff counts positive integers strictly below $u$, so it uses $\lceil u\rceil-1$ in place of $\lfloor u\rfloor$. These differ only at $n=2$. The boundary term counts only $d\in A_n$ with $d>\sqrt{2n}$ and $u\le k(n,d)<(\sqrt{2n}+1)/2$. The main characterization and the asymptotic estimate are unchanged.

For example, at $n=20$ both 7 and 8 meet the boundary inequalities, but only 7 is unavoidable. [`example_20`](GaussianWalks/Count.lean) verifies $A_{20}=\{1,2,3,4,5,6,7,10,20\}$.

## Proof index

| Paper | Declarations | Source |
| --- | --- | --- |
| Walk definitions | `step_iff`, `mem_A_iff_sequence` | [Basic](GaussianWalks/Basic.lean) |
| Divisor obstruction | `crossing`, `divisor`, `of_dvd` | [Crossing](GaussianWalks/Crossing.lean), [Divisor](GaussianWalks/Divisor.lean), [Main](GaussianWalks/Main.lean) |
| Theorem 2.1 and Question 1 | `theorem_2_1`, `unavoidable_iff`, `infinite_iff` | [Main](GaussianWalks/Main.lean), [Sequence](GaussianWalks/Sequence.lean) |
| Lemma 2.2 and Theorem 2.5 | `forced`, `lemma_2_2`, `theorem_2_5` | [Forced](GaussianWalks/Forced.lean) |
| Lemma 2.3 | `Segment`, `lemma_2_3`, `zigzag_route` | [Zigzag](GaussianWalks/Zigzag.lean) |
| Corollary 2.4 | `corollary_2_4` | [Main](GaussianWalks/Main.lean) |
| Theorem 2.6 | `count_at`, `exact_count`, `theorem_2_6_corrected`, `theta_spec` | [Count](GaussianWalks/Count.lean), [Formula](GaussianWalks/Formula.lean) |
| Corollary 2.7 | `divisor_bound`, `count_error`, `corollary_2_7` | [Asymptotic](GaussianWalks/Asymptotic.lean) |
| Section 3 | `question_2`, `question_4`, `question_5` | [Questions](GaussianWalks/Questions.lean) |

For Question 5, $K$ is positive. Every $mp$ with $1\le m\le K$ and $p\ge 2K+1$ prime works. All further solutions are below $(K^2+6K+6)^2$.

## Verification

The project pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. In a fresh unpacked copy with Elan installed, run `lake exe cache get` to fetch the dependency cache. Run `./verify.sh` in this directory to execute the following checks.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v GaussianWalks
```

[Audit.lean](Audit.lean) checks transitive dependencies for every project declaration and rejects any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. It also prints the dependencies of the main statements. The last command replays the compiled project modules through Lean's kernel.
