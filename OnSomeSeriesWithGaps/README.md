# On some series with gaps

Lean 4 formalization of the paper by **Sai Teja Somu, Johnathan Haw, Vincent Nguyen and Duc Van Khanh Tran**, [*Journal of Mathematical Analysis and Applications* **528** (2023), 127479](https://doi.org/10.1016/j.jmaa.2023.127479). The theorem numbering follows the annotated manuscript JMAA-22-3288. Section 4 proposes future research and contains no asserted theorems.

The main evaluation is [`Gaps.cubic_series`](Gaps/Paper.lean). For every positive integer $k$ it proves

$$
\sum_{n=1}^{\infty}\sum_{m=0}^{\infty}\frac{1}{(n+km)^3}
=\zeta(3)+\frac{\pi^2}{6k}
+\frac{1}{2k^4}\sum_{j=1}^k j\,(\log\Gamma)^{(3)}(j/k).
$$

It uses Mathlib's `riemannZeta`, `Real.Gamma` and `iteratedDeriv`. For $k=2$, `cubic_two` gives $\pi^2/12+7\zeta(3)/16$. The proof of [equation (1)](Gaps/Primes.lean) also shows that infinitely many primes satisfy $p\equiv 3$ or $5\pmod 8$.

## Reproduce the verification

The project pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. With Elan installed, run these commands from the directory containing `lakefile.toml`. The first command downloads the dependency cache for a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v Gaps
```

[Audit.lean](Audit.lean) inspects the transitive axiom dependencies of every declaration in the imported project modules, including helpers. It fails if the set of declarations is empty or any dependency falls outside `propext`, `Classical.choice` and `Quot.sound`. It also prints the dependencies of the main theorems. The final command replays the project modules through the Lean kernel.

## Theorem index

Import `Gaps` and use the namespace `Gaps`.

| Paper | Lean declarations | File |
| --- | --- | --- |
| Proposition 1(a), generating functions | `proposition_1a`, `proposition_1a_one`, `proposition_1a_mul` | [Generating](Gaps/Generating.lean) |
| Exceptional case of 1(a) | `proposition_1a_diagonal` | [Diagonal](Gaps/Diagonal.lean) |
| Proposition 1(b), roots of unity | `root_filter`, `proposition_1b` | [Generating](Gaps/Generating.lean) |
| Original double sums and special functions | `F_eq`, `F₂_eq`, `lerch_sum`, `zeta_eq_riemannZeta`, `cubic_series` | [Paper](Gaps/Paper.lean) |
| Proposition 2, real exponents and gaps | `progression_bounds`, `proposition_2` | [Limit](Gaps/Limit.lean) |
| Summation with periodic weights | `weighted`, `plain`, `eta_sum` | [Rows](Gaps/Rows.lean) |
| Corollaries 1, 2, 3, 5, 7 and 8 | `corollary_1`, `corollary_2`, `corollary_3`, `corollary_5`, `corollary_7`, `corollary_8` | [Corollaries](Gaps/Corollaries.lean) |
| Corollaries 4 and 6 | `beta_sum`, `beta_odd`, `zeta_even`, `eta_even`, `corollary_4`, `corollary_6` | [Special](Gaps/Special.lean) |
| Polygamma and derivatives of log Gamma | `polygamma_eq_deriv`, `cubic_logGamma` | [Polygamma](Gaps/Polygamma.lean) |
| Section 3 | `series_product`, `equation_1`, `infinitely_many_selected`, `infinitude_of_primes` | [Primes](Gaps/Primes.lean) |

## Reading the statements

Lean's indices start at zero. The term `row k s n` is the inner sum $R_n=\sum_{m\ge0}(n+1+km)^{-s}$. The lemma `row_sum` proves its convergence. Positive outer sums use `HasSum`, which includes convergence. For alternating series, `OrderedSum` records convergence of the ordinary partial sums in increasing order. This distinction matters at $s=2$, where absolute convergence fails. The series defining $\eta(1)$ is also taken in increasing order.

The complex generating functions use the same shift. `W_sum`, `F_sum` and `F₂_sum` establish convergence on the closed unit disks for the exponents in Proposition 1. In 1(b) the common exponent assumption is $s\ge3$ and both steps are positive. The root filter works for any chosen $a$th root, including the principal power in the paper.

The signed even Euler numbers use the Bernoulli polynomial formula
$E_{2p}=-4^{2p+1} B_{2p+1}(1/4)/(2p+1)$.
The polygamma series is used for positive orders and positive real arguments. Its equality with the indicated derivative of $\log\Gamma$ is proved from log convexity, the Gamma recurrence and local differentiation of convergent series.

## Manuscript corrections and exceptional values

- **Corollary 1** follows the PDF annotation removing the extra divisor 2 from the first term inside the parentheses. The result is $\tfrac12(\zeta(s-1)+(1-2^{-s})\zeta(s))$.
- **Corollary 4** follows the annotation multiplying the Bernoulli term inside the parentheses by $4^p$. That term is $-4^p B_{2p}/2$.
- **Proposition 1(a)** requires $z_2\ne z_1^k$ when written as a quotient. The cross-multiplied identity holds everywhere on the two closed disks. At equality the separate formula is
  $F_{k,s}(z,z^k)=\sum_{n\ge0}(1+\lfloor n/k\rfloor)z^{n+1}/(n+1)^s$.

## Proof choices

Proposition 2 compares each summand with the difference of successive values of $x^{1-s}/(k(s-1))$. The scaled sum lies between $1/(k(s-1))$ and that value plus $1/n$. This gives a limit for real starting points and controls the boundary terms in the corollaries.

The recurrence $R_n-R_{n+k}=(n+1)^{-s}$ permits telescoping with periodic weights. At $s=2$, subtracting the limiting value $1/k$ from $(n+1)R_n$ leaves a vanishing boundary term. The sum of the alternating weights over each even period is zero.

For equation (1), the two Euler products use the quadratic character modulo 8 and its square. The Fourier series of the second Bernoulli polynomial at $1/8$ and $3/8$ gives their ratio. A finite product of the selected rational factors would contradict the irrationality of $\sqrt{2}$.
