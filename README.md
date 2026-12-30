# Signed powers and equidistribution on the circle

This Lean 4 project accompanies the paper
[Signed powers and equidistribution on the circle](https://mathdiscoveries.org/results/signed-powers-equidistribution-circle),
the [mathematical statement](sources/target.md) and
[written proof](sources/proof.md).

Throughout, p is prime and M is an infinite set of positive integers prime to p.
The signed weight of an integer is the minimum number of terms of the form
±pᵉ needed to sum to it, with nonnegative integer exponents and repetitions
allowed. Condition (A) requires the weights of Dm to tend to infinity along M
for each fixed positive integer D.

The compared theorem `signedPowerEquivalences` proves that (A) is equivalent
to weak convergence of the multiplication-by-m pushforwards to Haar probability
along M for every ergodic invariant probability of positive entropy for
multiplication by p on the circle. It also proves the zero-word and diagonal
criteria and the shifted bounds under (A), with the targets, budgets and
packing-null shift sets specified in the statement.

The compared theorem `signedPowerCriterion` includes these conclusions and
adds the finite-prime-support case and the ternary powers-of-two law. It
takes no further hypothesis: the [unit equation input](BARRIERS.md) used in
§9 is proved in its rational case from the Lean library Subspace-Theorems
(see "Code from Subspace-Theorems" below). Both proofs are in
`Assembly.lean`.

## Proof modules

* `Selection` constructs separated p-adic rows under (A) in every infinite
  subfamily of M.
* `Divergence`, `Sampling` and `Information` prove the finite divergence
  estimate and the random subset and variance bounds used in resampling.
* `Mixture`, `Replacement` and `Sliding` bound one conditional replacement
  for finite laws and the sum of overlapping residual entropy drops.
* `Role` and `Tuples` apply the sampling bounds at a fixed tuple position,
  given the information bounds and the single replacement estimate.
* `FiniteLaw`, `Chain`, `Observed`, `WindowInfo` and `Resampling` instantiate
  the role estimate with conditional information for finite input laws.
* `Hybrid` and `ProductRole` treat a product of bounded window tests and
  sum one replacement over the active positions of each row.
* `GoodPrefix` and `RowFrequency` bound the frequency of high conditional
  entropy in terms of the input prefix entropy.
* `Modular` proves the carry bound for sums of shifted p-adic products.
  `Phases` and `Character` give contraction for a final block with the
  required small-set probability bound, including frequencies divisible by p.
* `TailPhase`, `Spread`, `Tower` and `ConditionalPhase` apply this contraction
  to conditional character means for product windows using an entropy threshold.
* `Circle`, `Bernoulli`, `Coding`, `Entropy` and `Converse` prove the implication
  from circle convergence to (A).
* `Branch` through `Unpredictable` use positive entropy and ergodicity
  to bound the probability of predicting a long digit block from a finite
  segment of its future. `MaxAtom` through `OrbitIntegral` apply this to
  conditional character means. `Decay` proves (A) implies circle convergence
  and assembles the equivalence in `circle_criterion`.
* `Cost`, `Rotation`, `Dimension` and `Bounds` develop the cycle and uniform costs,
  dimension inequalities and the diagonal consequence of the zero-word law.
* `Carry`, `Position`, `Decoder`, `Sparse` and `Diagonal` prove the converse
  implications from the diagonal upper test and the zero-word law to (A).
* `Residues`, `Free`, `Gaps`, `Schedule`, `Windows`, `Dilution` and `Lower`
  prove the four lower bounds for targets containing the zero word,
  for every budget and every infinite family of multipliers prime to p.
* `Run` through `PeriodicLower` prove both lower bounds for infinitely many
  visits to an arbitrary target under finite prime support. They use an
  infinite residue subfamily of the multipliers.
* `ProductBound`, `Draw`, `Polynomial`, `GoodRows` and `PolynomialBound` give
  the resampling estimate for polynomial tests and a lower bound on the
  real part of the resampled sum in terms of prefix entropy.
* `Arc` through `RowCost` construct a polynomial test and control its sum
  along one row. `Loss` and `Estimate` prove the finite cost estimate for
  uniform laws on lifts of distinct residues.
* `Counting`, `Cover` and `UniformInput` reduce the shifted packing bound for
  δ ≥ c under (A) to the finite cost inequality for uniform inputs.
* `Main` proves the shifted bounds under (A) in `shifted_upper`.
  Its `dimension_criteria` proves both the zero-word and diagonal
  equivalences with (A).
* `Haar` through `Full` give full dimensions for the two unshifted visit sets
  when the budget is at least the uniform cost, for nonempty proper targets
  of positive word length. This range includes the ternary case at and above
  a budget of one third.
* `Signed` and `Arithmetic` reduce bounded weights under finite prime support
  on an infinite subfamily for a fixed positive multiplier D to infinitely
  many nondegenerate solutions of a rational unit equation.
* `UnitEquation` proves finiteness for rational coefficients and products
  of finitely generated rational groups from the number-field unit equation
  theorem of Subspace-Theorems.

See [the proof map](lean-proof.md) for the scope of each result.

## Building the library

Use Lean and Mathlib v4.35.0. Run
`lake build SignedPowerCriterionEquidistributionPositiveEntropy` for the library
and `lake build SignedPowerCriterionEquidistributionPositiveEntropy.Verify`
for axiom reports on the declarations listed there. Run `lake build Challenge Solution`
to build the comparison modules. Only Challenge uses placeholder proofs.

## Code from Subspace-Theorems

`ArithmeticHeights/` and `DiophantineApproximation/` are 141 files copied from
[github.com/rwst/Subspace-Theorems](https://github.com/rwst/Subspace-Theorems)
by Ralf Stephan, at commit `e345643`, under the Apache License 2.0. Its
licence is kept in `LICENSE-Subspace-Theorems`, and every file keeps its
copyright header. They are the import closure of
`DiophantineApproximation/UnitEquationSeveral.lean`, whose theorem
`NumberField.finite_setOf_sum_mem_eq_one` (the unit equation in several
variables, credited there to Bombieri and Gubler) `rational_unit_finiteness` applies
to the field of rationals. Four files were changed so that they build with
this package's Mathlib (v4.35.0); each says so under its header:
`ArithmeticHeights/GramCovolume.lean` and `ArithmeticHeights/SUnitTheorem.lean`
(one import each), `ArithmeticHeights/PrekopaLeindler.lean` (one theorem
renamed) and `DiophantineApproximation/ModuleCovolume.lean` (one `simp` made
explicit). Each file names its upstream source in the header. The copies of
`ArithmeticHeights/Absolute.lean` and `ArithmeticHeights/Arakelov.lean`
omit the custom `positivity` tactic extensions.
`Verify.lean` prints the axioms of each declaration explicitly listed there, including declarations from Subspace-Theorems.

## Related formalization

The [Tau Ceti project](https://github.com/TauCetiProject/TauCeti/tree/2d55339fe6eab663d6e989e60e37a92d30ad26cc)
contains a number-field version of the unit equation theorem used in Section 9.
Its proof has not been incorporated here; the one used is that of
Subspace-Theorems.

## Prior Work and Antecedents

- **Jan-Hendrik Evertse, Hans Peter Schlickewei, and Wolfgang M. Schmidt** (2002), *"Linear equations in variables which lie in a multiplicative group"* (`https://arxiv.org/abs/math/0409604`) — For finite prime support, this package's Section 9 absorbs the fixed nonzero coefficients into the rational units by adjoining the prime divisors of D to S ∪ {p}. The Lean proof unit_equation_obstruction reduces failure of signed-power escape under finite prime support to infinitely many nondegenerate solutions. The paper cites Theorem 1.1 for the finiteness input; Lean proves the rational case it needs, rational_unit_finiteness, from Subspace-Theorems, and does not prove the complex statement. DOI 10.2307/3062133.
- Ralf Stephan, *[Subspace-Theorems](https://github.com/rwst/Subspace-Theorems)*, Lean 4 library, commit `e345643` (2026), Apache-2.0. Its theorem `NumberField.finite_setOf_sum_mem_eq_one` proves `rational_unit_finiteness` here; 141 of its files are included (see "Code from Subspace-Theorems").
- Enrico Bombieri, Walter Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006). The unit equation in several variables and the Subspace Theorem, in the form the copied library proves. Cited in the copied files of Subspace-Theorems; not read.
- Jan-Hendrik Evertse, Kálmán Győry, *Unit Equations in Diophantine Number Theory*, Cambridge University Press (2015). Unit equations in two and several variables, `DiophantineApproximation/UnitEquation.lean` and `UnitEquationSeveral.lean`. Cited in the copied files of Subspace-Theorems; not read.
- `DiophantineApproximation/UnitEquationSeveral.lean` credits Jan-Hendrik Evertse and, separately, Alfred J. van der Poorten and Hans Peter Schlickewei for the finiteness of nondegenerate solutions of the unit equation in several variables. The file names no specific publication of theirs. The original works were not read.
- Paul Vojta, *Diophantine Approximations and Value Distribution Theory*, Lecture Notes in Mathematics 1239, Springer (1987). The Subspace Theorem for forms in general position, `DiophantineApproximation/GeneralPosition.lean` and `SubspaceGeneralPosition.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Wolfgang M. Schmidt, *Simultaneous approximation to algebraic numbers by rationals*, Acta Mathematica 125 (1970), 189–201. The Subspace Theorem steps for the linear form and simultaneous systems are proved in `DiophantineApproximation/SimultaneousSubspaces.lean`. The copied file credits Schmidt (1970). The original paper was not read in full.
- Boris Adamczewski, Yann Bugeaud and Florian Luca, *Sur la complexité des nombres algébriques* (2004), and Boris Adamczewski and Yann Bugeaud, *On the complexity of algebraic numbers I. Expansions in integer bases* (2007). The Subspace Theorem step of the transcendence criterion for stammering sequences, `DiophantineApproximation/RepetitionSubspaces.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Augustin-Louis Cauchy (1812) and Jacques Philippe Marie Binet (1812). The Cauchy–Binet identity, proved in `ArithmeticHeights/CauchyBinet.lean`. Cited in the copied files of Subspace-Theorems; not read.
- John William Scott Cassels, *An Introduction to the Geometry of Numbers*, Springer (1959). Lattices, successive minima and reduced bases in `ArithmeticHeights/` and `DiophantineApproximation/`. Cited in the copied files of Subspace-Theorems; not read.
- Wolfgang M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics 785, Springer (1980). Used in `ArithmeticHeights/Nonarchimedean.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Thomas Struppeck, Jeffrey D. Vaaler, *Inequalities for heights of algebraic subspaces and the Thue–Siegel principle*, in *Analytic Number Theory* (Allerton Park, 1989), Birkhäuser (1990), 493–528. Used in `ArithmeticHeights/Nonarchimedean.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Marc Hindry, Joseph H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts in Mathematics 201, Springer (2000). Heights, Gauss's lemma and Siegel's lemma in `ArithmeticHeights/` and `DiophantineApproximation/`. Cited in the copied files of Subspace-Theorems; not read.
- Henri Cohen, *Advanced Topics in Computational Number Theory*, Springer (2000). Pseudo-bases, `ArithmeticHeights/PseudoBasis.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Ralf Stephan, *[Line counts and a census for the exceptions to ‖(3/2)^n‖ ≥ (3/4)^n, with an application to Waring's problem](https://doi.org/10.13140/RG.2.2.15019.20008)*, preprint (2026), doi:10.13140/RG.2.2.15019.20008. Used in `DiophantineApproximation/SubspaceKeyInequality.lean`. Cited in the copied files of Subspace-Theorems; not read.
- William C. Abram and Jeffrey C. Lagarias study unrestricted multipliers prime to three in [Intersections of multiplicative translates of 3-adic Cantor sets](https://arxiv.org/abs/1308.3133).
- William C. Abram, Artem Bolshakov and Jeffrey C. Lagarias give a bound for exact omission by powers of two in [Intersections of multiplicative translates of 3-adic Cantor sets II](https://arxiv.org/abs/1508.05967).
- Robert I. Saye checks two omission conjectures for powers of two using periods of their trailing ternary digits in [On two conjectures concerning the ternary digits of powers of two](https://arxiv.org/abs/2202.13256).
- Xuyi Ren and Christian Roettger study finite ternary blocks in powers of two and averages for leading digits in [Ternary digits of powers of two](https://arxiv.org/abs/2511.03861).
- Sebastian Tim Holdum, Frederik Ravn Klausen and Peter Michael Reichstein Rasmussen count exponents for which a power has few digits above half the prime base in [Powers in prime bases and a problem on central binomial coefficients](https://arxiv.org/abs/2601.09510).
- Timofei Iuzhakov proves zero Hausdorff and packing dimensions for dyadic exact omission of the ternary digit 2 (Theorem 1.1 and Corollary 6.2) and treats exact omission, including moving targets with prescribed shifts, in [Zero dimension for the real exceptional set and vanishing 3-adic nesting constants](https://github.com/ppadfoot/lagarias-zero-dimension); his uniform affine estimate (Proposition 9.2) also yields the zero-frequency endpoint (δ = 0) by sparse corrections. Conjunct 6 of `signedPowerCriterion` extends this ternary powers-of-two endpoint to all budgets δ ∈ [0, 1] with Hausdorff and packing dimensions min(1, 3δ) for both infinitely many and all visits, and conjunct 4 of `signedPowerEquivalences` (and of `signedPowerCriterion`) gives emptiness below the minimum cycle cost and shifted dimension upper bounds under (A) for every prime p, infinite M of positive integers coprime to p, d ≥ 1, nonempty proper W ⊆ {0, …, p − 1}^d, δ ∈ [0, 1], and shift sets J m of packing dimension zero for all m ∈ M; both are proved here independently without using Iuzhakov's estimate.
- Catalin Badea and Sophie Grivaux discuss Bernoulli Fourier bounds in [Around Furstenberg's times p, times q conjecture](https://arxiv.org/abs/2303.01089).
- Jeffrey C. Lagarias poses Conjecture B in [Ternary expansions of powers of 2](https://arxiv.org/abs/math/0512006).
- Elon Lindenstrauss, David Meiri and Yuval Peres treat averaged convergence in [Entropy of convolutions on the circle](https://arxiv.org/abs/math/9905213).
- Peter Burton and Kate Juschenko study weak limits of pushforwards along sublacunary sets of multipliers, without invariance, in [Rudolph–Johnson without dynamics](https://arxiv.org/abs/2610.07317).
- David Meiri treats uniform distribution of the orbits of almost every point under invariant measures of positive entropy in [Entropy and uniform distribution of orbits in T^d](https://doi.org/10.1007/BF02780327) (1998). Cited as reported by Lindenstrauss, Meiri and Peres and in the zbMATH review. The original work was not read.
- Aimee S. A. Johnson and Daniel J. Rudolph treat averaged convergence along powers of q in [Convergence under ×q of ×p invariant measures on the circle](https://doi.org/10.1006/aima.1995.1052) (1995). Cited as reported by Badea and Grivaux. The original work was not read.
- Julius R. Blum and Bernard Epstein bound Fourier coefficients of Bernoulli measures with positive weights whose digit polynomial has no zero on the unit circle in [On the Fourier–Stieltjes coefficients of Cantor-type distributions](https://doi.org/10.1007/BF02756822) (1974). Cited as reported by Badea and Grivaux. The original work was not read.

## Status

AI systems developed the mathematics, wrote the Lean proofs and checked the work. No human mathematician has yet refereed the proof.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
