# Mathematics in Lean

I use this repository to formalize my mathematical contributions in Lean 4.

- [Bounded clusters of practical numbers](BoundedGapsInPracticalNumbers/)
- [Tupper’s formula for *m* colours and *n* dimensions](TuppersSelfReferentialFormulaForMDimensionsAndNColors/), with Vidyanshu Mishra
- [On integer sequences in product sets](OnIntegerSequencesInProductSets/)
- [On Some Generalizations to Floor Function Identities of Ramanujan](OnSomeGeneralizationsToFloorFunctionIdentitiesOfRamanujan/), with Andrzej Kukla
- [On the distribution of numbers related to the divisors of $x^n-1$](OnTheDistributionOfNumbersRelatedToDivisorsOfXN-1/)

Each project includes Lean proofs, verification instructions, and a copy of the paper or a link to it.

## Divisors of $x^n-1$

I count positive integers $n$ for which a divisor of $x^n-1$ has constant term 1 and a prescribed sequence of coefficients in degrees 1 through $r$. The [Lean formalization](OnTheDistributionOfNumbersRelatedToDivisorsOfXN-1/) proves Lemmas 3.1–3.5 and [Theorem 3.6](OnTheDistributionOfNumbersRelatedToDivisorsOfXN-1/DivisorDensity/Main.lean#L45) of my [paper](https://doi.org/10.1016/j.jnt.2016.06.004), including the natural density $1/\ell$ and the error bound for the counting function.

## Floor function identities of Ramanujan

The [Lean formalization](OnSomeGeneralizationsToFloorFunctionIdentitiesOfRamanujan/) proves the three Ramanujan identities, Theorems 2 and 3, and the corollaries and lemmas in our [paper](https://math.colgate.edu/~integers/w33/w33.pdf).

**A small correction to Theorem 1.** The residue hypothesis applies only at positive integers, while a floor can change at any integer. A sufficient fix is to require the smallest inverse value in the chain to be nonnegative. For increasing functions this means $f^{-1}(nm+a-1)\ge 0$. For decreasing functions it means $f^{-1}(nm+b+1)\ge 0$. The [project README](OnSomeGeneralizationsToFloorFunctionIdentitiesOfRamanujan/#theorem-1-corrected) gives the full corrected statement and both counterexamples and explains why the correction works. The other results hold without this added hypothesis.
