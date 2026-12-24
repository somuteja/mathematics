# Mathematics in Lean

I use this repository to formalize my mathematical contributions in Lean 4.

- [Bounded clusters of practical numbers](BoundedGapsInPracticalNumbers/)
- [Tupper’s formula for *m* colours and *n* dimensions](TuppersSelfReferentialFormulaForMDimensionsAndNColors/), with Vidyanshu Mishra
- [On integer sequences in product sets](OnIntegerSequencesInProductSets/)
- [On Some Generalizations to Floor Function Identities of Ramanujan](OnSomeGeneralizationsToFloorFunctionIdentitiesOfRamanujan/), with Andrzej Kukla
- [On the distribution of numbers related to the divisors of $x^n-1$](OnTheDistributionOfNumbersRelatedToDivisorsOfXN-1/)
- [On the coefficients of divisors of $x^n-1$](OnTheCoefficientsOfDivisorsOfXN-1/)
- [On power values of sum of divisors function in arithmetic progressions](OnPowerValuesOfSumOfDivisorsFunctionInArithmeticProgressions/), with Vidyanshu Mishra
- [On some series with gaps](OnSomeSeriesWithGaps/), with Johnathan Haw, Vincent Nguyen and Duc Van Khanh Tran
- [On unavoidable obstructions in Gaussian walks](OnUnavoidableObstructionsInGaussianWalks/), with Ram Krishna Pandey
- [Additive complements for a given asymptotic density](AdditiveComplementsOfGivenAsymptoticDensity/), with Alain Faisant, Georges Grekos and Ram Krishna Pandey
- [On Some Results on Practical Numbers](OnSomeResultsOnPracticalNumbers/), with Ting Hon Stanford Li and Andrzej Kukla
- [On Sums of Practical Numbers and Polygonal Numbers](OnSumsOfPracticalNumbersAndPolygonalNumbers/), with Duc Van Khanh Tran
- [Sumsets with Prescribed Lower and Upper Asymptotic Densities](SumsetsWithPrescribedLowerAndUpperAsymptoticDensity/), with Georges Grekos and Ram Krishna Pandey
- [Sumsets with Prescribed Lower and Upper Asymptotic Densities II](SumsetsWithPrescribedLowerAndUpperAsymptoticDensityII/), with Georges Grekos and Ram Krishna Pandey

Each project includes Lean proofs, verification instructions, and a copy of the paper or a link to it.

## Sumsets with Prescribed Lower and Upper Asymptotic Densities II

In our [paper](https://doi.org/10.2478/udt-2024-0007) in *Uniform Distribution Theory*, Georges Grekos, Ram Krishna Pandey and I [prove](SumsetsWithPrescribedLowerAndUpperAsymptoticDensityII/SumsetsII.lean) that for $0 < a \le b < 1$ and integers $k \ge 2$ and $h \ge 0$, there is a single set $A \subseteq \mathbb{N}$ such that $kA+B$ has lower asymptotic density $a$ and upper asymptotic density $b$ for every nonempty finite set $B \subseteq \mathbb{N}$ with $\max B-\min B=h$.

**Correction to Lemma 2.1.** The shifts $0$ and $h$ can leave gaps between the two intervals of residues. Lean verifies a [counterexample and a corrected formula](SumsetsWithPrescribedLowerAndUpperAsymptoticDensityII/SumsetsII/LemmaOne.lean). The [repair](SumsetsWithPrescribedLowerAndUpperAsymptoticDensityII/#correction-to-lemma-21) is straightforward. In the proof of Theorem 1, we can choose $p$ large enough that $h \le k(p-1)+1$. This closes the gaps and leaves Theorem 1 unchanged.

## Sumsets with Prescribed Lower and Upper Asymptotic Densities

Georges Grekos, Ram Krishna Pandey and I published this [paper](https://doi.org/10.1007/s00009-022-02139-7) in the *Mediterranean Journal of Mathematics* **19**, Article 201 (2022).

Given $0\le a\le b\le 1$ and an integer $k\ge 2$, we [construct](SumsetsWithPrescribedLowerAndUpperAsymptoticDensity/Sumsets/First.lean) a set $A\subseteq\mathbb{N}$ such that $kA$, the sum of $k$ copies of $A$, has lower asymptotic density $a$ and upper asymptotic density $b$.

We also [prove](SumsetsWithPrescribedLowerAndUpperAsymptoticDensity/Sumsets/Second.lean) that a single set $A$ can give these prescribed densities for $A+B$ simultaneously for every nonempty finite set $B\subseteq\mathbb{N}$.

## On Sums of Practical Numbers and Polygonal Numbers

In our [paper](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf), Duc Van Khanh Tran and I prove that every positive integer is the sum of a practical number and a [triangular number](OnSumsOfPracticalNumbersAndPolygonalNumbers/Polygonal/Triangular.lean), allowing zero as a triangular number. For each fixed integer $s \ge 4$, every sufficiently large integer is the sum of a practical number and [two $s$-gonal numbers](OnSumsOfPracticalNumbersAndPolygonalNumbers/Polygonal/Eventual.lean).

The [Lean proof of Proposition 12(a)](OnSumsOfPracticalNumbersAndPolygonalNumbers/Polygonal/Exceptions.lean) shows why one $s$-gonal number need not suffice. When $s \equiv 0$ or $4 \pmod{12}$, infinitely many positive integers cannot be written as the sum of a practical number and a single $s$-gonal number.

## On Some Results on Practical Numbers

In our [paper](https://math.colgate.edu/~integers/x68/x68.pdf), Ting Hon Stanford Li, Andrzej Kukla and I give a [criterion](OnSomeResultsOnPracticalNumbers/Results/Quadratic.lean) for a quadratic $ax^2+bx+c$ with positive integer coefficients to take infinitely many distinct practical values. We also [prove](OnSomeResultsOnPracticalNumbers/Results/Representations.lean) that every positive integer congruent to $1$ modulo $8$ is the sum of a square and a practical number. Each of the other seven residue classes contains infinitely many integers with no such representation.

**Correction to the proof of Theorem 3.3.** The progression $24n+11$ includes $227=15^2+2$, and $2$ is practical. The [Lean proof](OnSomeResultsOnPracticalNumbers/Results/Obstructions.lean) adds the condition $m\equiv 16\pmod{19}$ in each of the seven classes. This rules out the remaining possible practical summands $1,2,4,8$ and leaves the theorem unchanged.

## Additive complements for a given asymptotic density

In our [paper](https://arxiv.org/abs/1809.07584), Alain Faisant, Georges Grekos, Ram Krishna Pandey and I show that for any nonempty finite set $B\subseteq\mathbb{N}$ and any $\alpha\in[0,1]$, there is a set $A\subseteq\mathbb{N}$ such that $A+B$ has asymptotic density $\alpha$. We also show that for each integer $k\ge 2$, a single set $A$ can satisfy $d(jA)=j\alpha/k$ for every $1\le j\le k$, where $jA$ is the sum of $j$ copies of $A$.

The [Lean formalization](AdditiveComplementsOfGivenAsymptoticDensity/) includes [proofs following the paper](AdditiveComplementsOfGivenAsymptoticDensity/Complements/Paper.lean) and alternative proofs of both theorems. It makes the empty-set case of Theorem 1.2 explicit. If $B=\varnothing$, only $\alpha=0$ is possible. For Theorem 1.3, an irrational rotation gives the required densities even at $\alpha=1$.

## On unavoidable obstructions in Gaussian walks

In our [paper](https://doi.org/10.5281/zenodo.10629962), Ram Krishna Pandey and I study unit-step walks on the integer lattice. If a walk visits two points on the same row at distance $n$, which horizontal distances $d$ must occur? For positive integers $n$ and $d$, write $n=kd+r$ with $-d/2\le r<d/2$. Then $d$ is unavoidable exactly when $k>|r|$.

The [Lean proof](OnUnavoidableObstructionsInGaussianWalks/GaussianWalks/Sequence.lean) covers finite and infinite walks. The [project README](OnUnavoidableObstructionsInGaussianWalks/#counting-unavoidable-distances) gives the exact count of unavoidable distances and explains the cutoff and boundary term in Theorem 2.6.

## On some series with gaps

In our [paper](https://doi.org/10.1016/j.jmaa.2023.127479), Johnathan Haw, Vincent Nguyen, Duc Van Khanh Tran and I evaluate the double sum

$$
\sum_{n=1}^{\infty}\sum_{m=0}^{\infty}\frac{1}{(n+km)^3}
$$

for every positive integer $k$. For $k=2$, the sum is $\pi^2/12+7\zeta(3)/16$. The [Lean formalization](OnSomeSeriesWithGaps/) proves both propositions and all eight corollaries. It also [proves the Euler product](OnSomeSeriesWithGaps/Gaps/Primes.lean) over primes congruent to 3 or 5 modulo 8 and uses its value, $\sqrt{2}$, to show that infinitely many primes lie in these two classes combined.

## Power values of the sum of divisors

In our [paper](https://doi.org/10.1007/s13226-023-00367-5), Vidyanshu Mishra and I prove that for $a\ge 1$, $b\ge 0$ and $k\ge 2$, if $\sigma(an+b)$ is a perfect $k$-th power for one positive integer $n$, then it is a perfect $k$-th power for infinitely many such $n$. The [Lean formalization](OnPowerValuesOfSumOfDivisorsFunctionInArithmeticProgressions/) also proves that infinitely many solutions exist when $a$ and $b$ are coprime and the order of $b$ modulo $a$ is coprime to $k$.

**A minor discrepancy in Table 1.** Lean verifies that $70$ is the only positive multiple of 7 up to 100 with a square divisor sum, $\sigma(70)=144$. Thus $N(100;7,0,2)=1$, while the [preprint](https://arxiv.org/pdf/2201.06939v2#page=7) gives 2. [Recomputing the six larger rows](OnPowerValuesOfSumOfDivisorsFunctionInArithmeticProgressions/#section-3-and-table-1) also gives one fewer in the $0\bmod 7$ column each time. The discrepancy does not affect either theorem.

## Coefficients of divisors of $x^n-1$

In this [paper](https://doi.org/10.1016/j.jnt.2016.02.029) I show that any finite integer sequence can occur as the first nonconstant coefficients of a divisor of some $x^n-1$. The [Lean formalization](OnTheCoefficientsOfDivisorsOfXN-1/) also proves the prescribed factor count result and the sharp bounds on coefficient heights.

**Correction to the proof of Proposition 2.1.** On page 287 the second factor in the two-factor construction should be $\Phi_{2N}$ in place of $\Phi_{p'}$. The proposition holds as stated. The [project README](OnTheCoefficientsOfDivisorsOfXN-1/#correction-to-the-proof-of-proposition-21) explains the correction and includes commands to check both identities in Lean.

## Divisors of $x^n-1$

I count positive integers $n$ for which a divisor of $x^n-1$ has constant term 1 and a prescribed sequence of coefficients in degrees 1 through $r$. The [Lean formalization](OnTheDistributionOfNumbersRelatedToDivisorsOfXN-1/) proves Lemmas 3.1–3.5 and [Theorem 3.6](OnTheDistributionOfNumbersRelatedToDivisorsOfXN-1/DivisorDensity/Main.lean#L45) of my [paper](https://doi.org/10.1016/j.jnt.2016.06.004), including the natural density $1/\ell$ and the error bound for the counting function.

## Floor function identities of Ramanujan

The [Lean formalization](OnSomeGeneralizationsToFloorFunctionIdentitiesOfRamanujan/) proves the three Ramanujan identities, Theorems 2 and 3, and the corollaries and lemmas in our [paper](https://math.colgate.edu/~integers/w33/w33.pdf).

**A small correction to Theorem 1.** The residue hypothesis applies only at positive integers, while a floor can change at any integer. A sufficient fix is to require the smallest inverse value in the chain to be nonnegative. For increasing functions this means $f^{-1}(nm+a-1)\ge 0$. For decreasing functions it means $f^{-1}(nm+b+1)\ge 0$. The [project README](OnSomeGeneralizationsToFloorFunctionIdentitiesOfRamanujan/#theorem-1-corrected) gives the full corrected statement and both counterexamples and explains why the correction works. The other results hold without this added hypothesis.
