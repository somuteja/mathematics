# On a generalization of Tupper’s formula for m colours and n dimensions

Lean 4 formalization of the paper by Sai Teja Somu and Vidyanshu Mishra.
The local PDF is [arXiv:2109.11013v1](https://arxiv.org/abs/2109.11013v1).
Numbering follows that version. The [journal article](https://doi.org/10.1016/j.disc.2023.113600)
appeared in *Discrete Mathematics* 346 (12), 113600 (2023).

Start with [Theorem 1](Tupper/Formula.lean) or import `Tupper` to use all results.
For any family of colour sets in the integer box, the explicitly constructed
natural number `shift hS` works for every colour simultaneously. The theorem
is an equality of sets of **real points**. It includes the half-open boundary
conditions and excludes points outside the translated box.

## Check the proofs

Use Lean 4.35.0 via Elan. Run these commands in the directory containing this file.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker --fresh -v Tupper
```

On a fresh machine, run `lake exe cache get` first to fetch mathlib's compiled
dependencies. The toolchain and manifest pin the versions. The portable source
archive omits the generated Lake directory. The working copy reuses the
workspace's package cache through `.lake/packages`.

The audit traverses the declarations of every imported project module and
fails on any axiom beyond `propext`, `Classical.choice`, and `Quot.sound`.
It also prints the main statement and the axiom lists of the principal results.
The last command replays the root module and its imports in a fresh Lean kernel
environment. It can take longer than building the project.

## Correspondence with the paper

All declarations below are in the namespace `Tupper`.

| Paper | Lean | What is proved |
| --- | --- | --- |
| Lemma 3 | [Bits](Tupper/Bits.lean) · `sum_below`, `bit_sum`, `lemma3` | A finite sum of distinct integer powers of two has floor of its remainder modulo two equal to 1 exactly when the exponent 0 occurs. |
| Uniqueness in the proof of Theorem 1 | [Address](Tupper/Address.lean) · `address_inj` | Equality of the base-R numbers forces equality of the colour and every coordinate. |
| Equation (5) and Lemma 2 | [Formula](Tupper/Formula.lean) · `payload`, `shift`, `lemma2` | The quotient recovers the double sum and the remainder recovers the last coordinate's floor after translation. |
| Theorem 1 | [Formula](Tupper/Formula.lean) · `read_payload`, `graph_eq`, `theorem1` | The paper's inequality recovers each prescribed set using the same explicit shift. |
| Coloured union | [Formula](Tupper/Formula.lean) · `coloured_object` | Pairwise disjoint inputs give pairwise disjoint graphs whose union is the whole specified object. |
| Formula (1) | [Examples](Tupper/Examples.lean) · `original` | Tupper's monochrome inequality works on the 106 × 17 grid. |
| Formulas (2)–(4) | [Examples](Tupper/Examples.lean) · `rgb_formula`, `three_colours` | The three displayed tests use R = 68 on the 50 × 15 grid. |
| Figures 1–3 | [Figures](Tupper/Figures.lean) · `Figures.figure1`, `Figures.figures2_and_3` | The inequalities realize the three transcribed bitmaps. |

## Conventions and scope

- The dimension is `n = d + 1`. The proof covers every positive dimension, including all `n ≥ 2` in the paper. Side lengths and the number of colours are positive.
- Coordinates are indexed by `Fin (d+1)`. The last coordinate is `Fin.last d`. Colour `i : Fin m` has paper number `i.val + 1`. The first coordinate has weight Rⁿ, the last has weight R, and the colour has weight 1.
- Each input layer is an arbitrary set of integer vectors contained in the grid. Finiteness and nonnegativity of the encoded exponents are proved. Lean's naturals include zero, so equation (5) also covers an entirely blank object.
- The per-colour equalities hold even for overlapping layers. Pairwise disjointness enters when proving that the painted graphs are mutually disjoint.
- `bit t` means ⌊t − 2⌊t/2⌋⌋. The other remainder is integer Euclidean remainder. All real powers of two in the tests use integer exponents, including negative ones.
- The bitmap strings run top to bottom, with coordinates measured from the lower left. A dot is blank. Figure 1 omits the embedded image's blank left margin. Both red shades in Figure 2 denote the red layer. The embedded pixels were sampled and checked outside Lean. The Lean proofs concern the strings in the source, and do not certify PDF decoding or a particular decimal rendering of a shift.
