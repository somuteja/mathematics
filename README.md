# Mathematics in Lean

I use this repository to formalize my mathematical contributions in Lean 4.

- [Bounded clusters of practical numbers](BoundedGapsInPracticalNumbers/)
- [Tupper’s formula for *m* colours and *n* dimensions](TuppersSelfReferentialFormulaForMDimensionsAndNColors/), with Vidyanshu Mishra
- [On integer sequences in product sets](OnIntegerSequencesInProductSets/)
- [On Some Generalizations to Floor Function Identities of Ramanujan](OnSomeGeneralizationsToFloorFunctionIdentitiesOfRamanujan/), with Andrzej Kukla

Each project includes the paper, Lean proofs, and verification instructions.

## Floor function identities of Ramanujan

The [Lean formalization](OnSomeGeneralizationsToFloorFunctionIdentitiesOfRamanujan/) proves the three Ramanujan identities, Theorems 2 and 3, and the corollaries and lemmas in our [paper](https://math.colgate.edu/~integers/w33/w33.pdf).

**A small correction to Theorem 1.** The residue hypothesis applies only at positive integers, while a floor can change at any integer. A sufficient fix is to require the smallest inverse value in the chain to be nonnegative. For increasing functions this means $f^{-1}(nm+a-1)\ge 0$. For decreasing functions it means $f^{-1}(nm+b+1)\ge 0$. The [project README](OnSomeGeneralizationsToFloorFunctionIdentitiesOfRamanujan/#theorem-1-corrected) gives the full corrected statement and both counterexamples and explains why the correction works. The other results hold without this added hypothesis.
