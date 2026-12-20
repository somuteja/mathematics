# On Some Generalizations to Floor Function Identities of Ramanujan

Lean 4 formalization of Sai Teja Somu and Andrzej Kukla, [*On Some Generalizations to Floor Function Identities of Ramanujan*](OnSomeGeneralizationsToFloorFunctionIdentitiesOfRamanujan.pdf), *INTEGERS* **22** (2022), A33. [Published article](https://math.colgate.edu/~integers/w33/w33.pdf)

[RamanujanFloors.lean](RamanujanFloors.lean) imports the complete development. All results live in the `RamanujanFloors` namespace.

> [!IMPORTANT]
> **A small correction to Theorem 1.** Require the smallest inverse value in the chain to be nonnegative. The residue hypothesis applies only to positive integers, but a floor can also change at zero or a negative integer. Lean verifies [both counterexamples](RamanujanFloors/Inverse.lean) and [both corrected statements](RamanujanFloors/Chains.lean).
>
> **Theorems 2 and 3, Corollaries 4–7, Lemmas 8–10 and Ramanujan’s three identities hold without this extra condition.** Display (13) has a separate typographical error in the proof of Theorem 3.

## Corrections to the paper

### Theorem 1 (corrected)

Let $S\subseteq\mathbb R$ contain all positive integers, and let $f:S\to\mathbb R$ be strictly increasing or strictly decreasing. Suppose that $f(x)$ is an integer for every positive integer $x$. Let $a,b,m$ be positive integers with $a\le b$. Assume that for every $y\in\{a,a+1,\ldots,b\}$ the congruence

$$f(x)\equiv y\pmod m$$

has no solution in positive integers $x$.

**Increasing case.** If $f$ is strictly increasing, then for every positive integer $n$ such that $f^{-1}$ exists and **takes nonnegative values** at every integer in $[nm+a-1,nm+b]$, we have

$$
\left\lfloor f^{-1}(nm+a-1)\right\rfloor
=\left\lfloor f^{-1}(nm+a)\right\rfloor
=\cdots
=\left\lfloor f^{-1}(nm+b)\right\rfloor.
$$

**Decreasing case.** If $f$ is strictly decreasing, then for every positive integer $n$ such that $f^{-1}$ exists and **takes nonnegative values** at every integer in $[nm+a,nm+b+1]$, we have

$$
\left\lfloor f^{-1}(nm+a)\right\rfloor
=\left\lfloor f^{-1}(nm+a+1)\right\rfloor
=\cdots
=\left\lfloor f^{-1}(nm+b+1)\right\rfloor.
$$

By monotonicity, it suffices to check nonnegativity at the endpoint with the smallest inverse value. The [Lean proofs](RamanujanFloors/Chains.lean) use these equivalent endpoint conditions.

| Case | Additional hypothesis | Verified statement |
| --- | --- | --- |
| Increasing | $f^{-1}(nm+a-1)\ge 0$ | `theorem1_increasing_chain` |
| Decreasing | $f^{-1}(nm+b+1)\ge 0$ | `theorem1_decreasing_chain` |

### Why Theorem 1 needs a correction (pages 2 and 4)

**Where the proof fails.** In the increasing case the proof sets $c=\lfloor f^{-1}(nm+a-1)\rfloor$. It uses the forbidden residues at $c+1$ to infer $nm+b<f(c+1)$. But $c+1$ can be nonpositive. Then the hypotheses guarantee neither that $c+1$ belongs to the domain nor that $f(c+1)$ avoids those residues. The failure persists even for continuous functions defined on all of $\mathbb R$.

| Case | Function and parameters | Residues at positive integers | Failure of the predicted equality |
| --- | --- | --- | --- |
| Increasing | $f(x)=x+4+\max(x,0)$, $n=a=b=1$, $m=2$ | $f(r)=2r+4$ is even, so it avoids 1 modulo 2. | $f^{-1}(2)=-2$ and $f^{-1}(3)=-1$ have different floors. |
| Decreasing | $f(x)=3-x-\max(x,0)$, $n=1$, $m=a=b=2$ | $f(r)=3-2r$ is odd, so it avoids 2 modulo 2. | $f^{-1}(4)=-1$ and $f^{-1}(5)=-2$ have different floors. |

**Why this suffices.** If two preimages $u\le v$ have different floors, the integer $r=\lfloor v\rfloor$ satisfies $u<r\le v$. Since $u\ge 0$, the integer $r$ is positive. Monotonicity in the appropriate direction and integrality give $nm+a\le f(r)\le nm+b$, contradicting the residue hypothesis. This argument only evaluates $f$ at preimages and at a positive integer. It also works when $0$ lies outside the domain.

In [Chains.lean](RamanujanFloors/Chains.lean), `hinv` says that $g$ is a right inverse on the required integer interval, and `h0` is the added endpoint condition. [Corollaries 6 and 7](RamanujanFloors/Inverse.lean) use direct arguments excluding squares modulo 4 and cubes modulo 9. Corollary 6 even holds without the paper’s bound $n\ge b/a$.

### Display (13), page 11

**The upper endpoint is missing a factor of $n$.** Raising the upper bound to the power $k$ gives

$$A=l^k\left(n+\frac{\sum_i x_i}{l}\right)=l^k n+l^{k-1}\sum_i x_i.$$

The intended inequality is $A-1<a^k<A$. The endpoints are consecutive integers, so no integer $a^k$ lies between them. This corrects the proof and leaves the statement of Theorem 3 unchanged. See [`scaled_mean` and `predecessor`](RamanujanFloors/Roots.lean) and [`mean_floor`](RamanujanFloors/Several.lean).

## Build and verify

Run these commands in the folder containing this README. The project pins Lean 4.38.0-rc1, [mathlib](https://github.com/leanprover-community/mathlib4/tree/59eeb892afd065d2c2235b764388c2ea2f47e00b) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/cb243b0c74016b297981504d752af9e54cb37fe4). On a fresh checkout, run `lake exe cache get` first. The first build of Tau Ceti can take several minutes.

### Check the statements and axioms

```sh
lake build && lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks every declaration in the project, including private helpers, and prints the main statements. Compare these statements with the paper. Lean checks the proofs against exactly these hypotheses and conclusions. The audit rejects any dependency on an axiom outside `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`.

### Inspect Theorems 2 and 3

After `lake build`, paste the whole block into the terminal. To inspect another result, substitute its name from the [results table](#results) in both `#check` and `#print axioms`.

```sh
lake env lean --stdin <<'LEAN'
import RamanujanFloors
open RamanujanFloors
#print root
#check theorem2
#print axioms theorem2
#check theorem3
#print axioms theorem3
LEAN
```

For Theorem 2, check that the finite set $E$ is chosen **before** quantifying over $n,k$. For Theorem 3, check the three divisibility conditions and the threshold $l^{k-1}\sum_i x_i^2\le 2n$.

To recheck the two final proof files from source using the built dependencies, run

```sh
lake env lean RamanujanFloors/Finiteness.lean
lake env lean RamanujanFloors/Several.lean
```

### Replay the proofs

```sh
./verify.sh
```

[verify.sh](verify.sh) builds the library, runs the audit, exports every public theorem with its dependencies and replays the export in an empty kernel environment. This includes the proof of Ridout’s theorem used in Theorem 2. The [recorded run](Verification.txt) checked **138 declarations** and replayed **46 public theorems**. Look for `Lean default kernel accepts the solution` at the end. To replay the entire default build, including unrelated imported declarations, run `lake check`.

## Results

| Paper | Lean names | Source |
| --- | --- | --- |
| (1), (4), Corollaries 4–5 | `ramanujan1`, `hermite`, `corollary4`, `corollary5` | [Hermite](RamanujanFloors/Hermite.lean) |
| Theorem 1, corrected inverse chains | `theorem1_increasing_chain`, `theorem1_decreasing_chain` | [Chains](RamanujanFloors/Chains.lean) |
| Theorem 1, local versions and counterexamples | `theorem1_increasing`, `theorem1_decreasing`, `theorem1_counterexample`, `theorem1_decreasing_counterexample` | [Inverse](RamanujanFloors/Inverse.lean) |
| (2), Corollaries 6–7 | `ramanujan2`, `corollary6`, `corollary7` | [Inverse](RamanujanFloors/Inverse.lean) |
| Chen's two chains in the introduction | `chen_shifts`, `chen_sums` | [Introduction](RamanujanFloors/Introduction.lean) |
| Perfect-power obstruction | `not_power`, `predecessor`, `scaled_mean` | [Roots](RamanujanFloors/Roots.lean) |
| Lemmas 8–10, large-n case of Theorem 2, (3) | `lemma8`, `lemma9`, `lemma10`, `theorem2_large`, `ramanujan3` | [Pair](RamanujanFloors/Pair.lean) |
| (5), exception form, (6) | `exceptional_floors`, `exception_form`, `exception_close` | [Exceptions](RamanujanFloors/Exceptions.lean) |
| Diophantine estimate for Theorem 2 | `approximation_injective`, `ridout_bound` | [Approximation](RamanujanFloors/Approximation.lean) |
| Theorem 2 | `finite_exceptions`, `theorem2` | [Finiteness](RamanujanFloors/Finiteness.lean) |
| (8)–(10) | `mean_upper`, `mean_lower`, `product_lower` | [Means](RamanujanFloors/Means.lean) |
| (11)–(13), Theorem 3 | `mean_floor`, `theorem3` | [Several](RamanujanFloors/Several.lean) |

Floors have type `ℤ`. The function `root k x` is the real power with exponent $1/k$, used with nonnegative radicands and positive $k$. Positive integers are represented by naturals with positivity hypotheses where needed. The two infinite series are stated using `HasSum`, which includes convergence. The inner sum in Corollary 4 runs from $1$ to $n-1$. In Corollary 6 the residue proof removes the restriction on $n$. In Corollary 7 the shift runs from $1$ through $7$.

## Proof details

**Theorem 2.** The exception set consists of actual failures, with one finite set for all exponents. Lemma 9 uses $2^k \le 8n$ to avoid truncated subtraction in the exponent. For an exceptional pair, put $t=(3/2)^k$. The proof gives $0 \le 2n+1-2t < 1/(4t)$. Consequently the rational

$$q=\frac{(2n+1)2^{k-1}}{3^k}=\frac{2n+1}{2t}$$

satisfies $|1-q| \le 1/(8t^2)$. In lowest terms its denominator is a power of 3 and its numerator has exactly $k-1$ factors of 2. The latter recovers $k$, and $n=\lfloor t\rfloor$ recovers $n$. Lean proves that $q$ satisfies [Ridout's inequality](https://github.com/TauCetiProject/TauCeti/blob/cb243b0c74016b297981504d752af9e54cb37fe4/TauCeti/NumberTheory/DiophantineApproximation/Roth/Ridout.lean) at target 1, with numerator prime 2, denominator prime 3 and $\varepsilon=1/4$. Finiteness follows by injectivity. This replaces the appeal to Mahler's estimate (7) and does not require that estimate as a hypothesis.

**Theorem 3.** The shifts are indexed by `Fin l`. The bound is written as $l^{k-1}\sum_i x_i^2 \le 2n$ to preserve the half-integer threshold. The proof also allows zero shifts as long as the prime condition on the sum holds.
