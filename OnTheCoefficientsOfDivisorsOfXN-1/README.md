# On the coefficients of divisors of xⁿ − 1

Lean 4 formalization of Sai Teja Somu, [*Journal of Number Theory* **167** (2016), 284–293](https://doi.org/10.1016/j.jnt.2016.02.029).

For every positive factor count $m$ and every $n\ge 0$, a single divisor of some
$X^l-1$ with exactly $m$ irreducible factors contains every integer from $-n$ to
$n$ among its nonconstant coefficients. A separate construction realizes any
prescribed finite prefix of nonconstant coefficients. The last section gives
matching upper and lower estimates for the largest possible absolute coefficient.

## Verification

Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`
are pinned. Mathlib is the only direct package dependency. Its transitive
dependencies are recorded in `lake-manifest.json`. No sibling project is required.

With Elan installed, start at the root of the mathematics repository.
Skip the first line if you are already in the project directory.

```sh
cd OnTheCoefficientsOfDivisorsOfXN-1
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v Coefficients
```

`lake exe cache get` fetches the Mathlib build cache for a fresh installation.
[Audit.lean](Audit.lean) checks the axiom dependencies of every declaration in the
imported project modules, including helpers. It fails on anything outside
`propext`, `Classical.choice`, and `Quot.sound`. The last command replays the
project modules through Lean's kernel.

## Correction to the proof of Proposition 2.1

**Proposition 2.1 holds as stated.** On page 287 the proof for $m=2$ uses the
wrong second factor. This also affects the later construction for even $m$.
Neither the statement nor its hypotheses need to change.

Write $d=2N$ and $q=p'$ in the paper's notation. The new prime $q$ does
not divide $d$. The printed equation is

$$
\Phi_{dq}(X)\Phi_q(X)=\Phi_d(X^q).
$$

By Lemma 2.3 the correct identity is

$$
\boxed{\Phi_{dq}(X)\Phi_d(X)=\Phi_d(X^q).}
$$

If both equations held, cancellation of the nonzero polynomial $\Phi_{dq}$
would give $\Phi_q=\Phi_d$. Distinct indices give distinct cyclotomic
polynomials, and $q\nmid d$ implies $q\ne d$.

**Why the correction works.** Both $d$ and $dq$ divide $dq$, so the two
distinct irreducible factors on the corrected left side have product dividing
$X^{dq}-1$. If $[X^i]\Phi_d(X)=a_i$, then $[X^{qi}]\Phi_d(X^q)=a_i$.
Every required coefficient from the one-factor case therefore occurs at a
positive index in the two-factor case. Use this corrected pair wherever the
printed pair recurs in the even case.

**The Lean proof** takes a direct route for every $m\ge1$. Start with the
one-factor polynomial $\Phi_d$ and let $R$ cover all required indices.
Choose $m-1$ distinct primes $u>\max(d,R)$. Each extra factor satisfies

$$
\Phi_{u^2}(X)=1+X^u+\cdots+X^{(u-1)u}\equiv1\pmod{X^{R+1}}.
$$

The product retains every coefficient through degree $R$. Its $m$ indices
are distinct and all divide $l=d\prod_u u^2$, so the product divides $X^l-1$.
See [the construction and factor count](Coefficients/Suzuki.lean).

### Check the correction in Lean

After `lake build`, run this in the project directory. The two examples
prove the corrected equality and the failure of the printed equality for
every prime $q\nmid d$. The final lines display the proposition and its axioms.

```sh
lake env lean --stdin <<'LEAN'
import Coefficients
open Polynomial Coefficients

example {d q : ℕ} (hq : q.Prime) (h : ¬ q ∣ d) :
    cyclotomic (d*q) ℤ * cyclotomic d ℤ = (cyclotomic d ℤ).comp (X^q) :=
  lemma_2_3_b hq h

example {d q : ℕ} (hq : q.Prime) (h : ¬ q ∣ d) :
    cyclotomic (d*q) ℤ * cyclotomic q ℤ ≠ (cyclotomic d ℤ).comp (X^q) := by
  rw [← lemma_2_3_b hq h]
  intro e
  have he : q = d := cyclotomic_injective (mul_left_cancel₀ (cyclotomic_ne_zero _ ℤ) e)
  exact h (he ▸ dvd_refl q)

#check proposition_2_1
#print axioms proposition_2_1
LEAN
```

## Correspondence with the paper

Import `Coefficients` and open the `Coefficients` namespace.

| Paper | Declaration | Source |
| --- | --- | --- |
| Proposition 2.1 | `proposition_2_1`, `Exactly.card` | [Suzuki](Coefficients/Suzuki.lean) |
| Lemma 2.2 | `lemma_2_2` | [Primes](Coefficients/Primes.lean) |
| Lemma 2.3 | `lemma_2_3_a`, `lemma_2_3_b`, `lemma_2_3_c` | [Identities](Coefficients/Identities.lean) |
| Theorem 2.4 | `theorem_2_4`, `coefficient_surjective` | [Sequences](Coefficients/Sequences.lean) |
| Lemma 3.1 | `lemma_3_1` | [Sequences](Coefficients/Sequences.lean) |
| Equation (6) | `H_isGreatest` | [Height](Coefficients/Height.lean) |
| Theorem 4.1 | `theorem_4_1` | [Height](Coefficients/Height.lean) |
| Corollary 4.2 | `corollary_4_2` | [Corollaries](Coefficients/Corollaries.lean) |
| Theorem 4.3 | `squarefree_lower`, `theorem_4_3` | [Height](Coefficients/Height.lean) |
| Corollary 4.4 | `corollary_4_4` | [Corollaries](Coefficients/Corollaries.lean) |

The scope is the paper's numbered propositions, lemmas, theorems and corollaries.
Historical results cited in the introduction are background.

### Factors and coefficients

All polynomials are in $\mathbb Z[X]$. Irreducibles are counted up to associates
using monic representatives. `Exactly.card` proves the count for the full set of
monic irreducible divisors. Proposition 2.1 uses positive $m$ and restricts the
coefficient index to $1\le i\le\deg f$, including when the target value is zero.

[Lemma 2.2](Coefficients/Primes.lean) gives a set of $t$ primes strictly between
$b$ and $2b$ for some $b\ge 2$. Consequently any two sum to more than the largest.
For an odd number of these primes the [cluster identity](Coefficients/Cluster.lean)
gives

$$
(1+X)\Phi_{2\prod p}(X)\equiv 1+\sum_p X^p\pmod{X^{2b+1}}.
$$

Successive odd and even coefficients give opposite signs. The
[correction above](#correction-to-the-proof-of-proposition-21) explains how
to obtain exactly $m$ factors while retaining these coefficients.

Theorem 2.4 reads `a : ℕ → ℤ` only at indices 1 through $r$. It also ensures
$f(0)=1$ and $\deg f\ge r$. Lemma 3.1 interleaves the two sequences at even and
odd indices. `IsRelPrime` says every common divisor is a unit.
[Basic](Coefficients/Basic.lean) adapts the Euler coordinates and normalized
cyclotomic factors from the author's distribution-paper project. `jet_eq`
identifies reduction modulo $X^{r+1}$ with equality through coefficient $r$.

### Heights

For $n>0$, `D n` is the divisor count and `H r n` is the maximum of
$|[X^r]f|$ over all divisors of $X^n-1$, including both signs. For fixed $r$,
the upper bound holds for all positive $n$ and the lower bound for every
squarefree $n>1$. The leading term is $D(n)^r/(2^r r!)$ and both errors are
bounded by constants depending only on $r$ times $D(n)^{r-1}$ for $r\ge1$.

[Traces](Coefficients/Traces.lean) applies Möbius inversion to the logarithmic
derivative of each normalized factor. [Estimate](Coefficients/Estimate.lean)
uses the coefficient recurrence for $f'=f(f'/f)$ to bound the difference
between $r![X^r]f$ and $([X]f)^r$. The complementary factor gives
$|[X]f|\le D(n)/2$ for $n>1$, with equality attainable for squarefree $n$.
The case $n=1$ is handled separately.

[Divisors](Coefficients/Divisors.lean) and [Primorial](Coefficients/Primorial.lean)
prove the divisor growth estimates used in the corollaries. Both corollaries
give an explicit quantifier for a real error sequence tending to zero in the
exponent $(r\log 2+\varepsilon)/\log\log n$. The multiplicative error can thus
be taken to be zero. The lower sequence uses the product of primes at most $k$,
which tends to infinity by `primorial_tendsto`.
