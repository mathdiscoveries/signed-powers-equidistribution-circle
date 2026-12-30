# Arithmetic input

Neither compared theorem takes an external hypothesis. The circle
equivalence, both dimension criteria and the shifted bounds in
`signedPowerEquivalences` use none, and neither do the finite prime support
implication and its powers-of-two application in `signedPowerCriterion`.

Section 10 of the paper (Section 9 of proof.md) cites the finiteness
consequence of [Theorem 1.1 of Jan-Hendrik Evertse, Hans Peter Schlickewei
and Wolfgang M. Schmidt (2002)](https://doi.org/10.2307/3062133) for a
finitely generated subgroup of the complex torus. The paper needs only finiteness of nondegenerate
solutions of rational unit equations. Lean proves this for fixed rational
coefficients and coordinates in a finitely generated subgroup of the
rational units. `rational_unit_finiteness` applies the number-field
unit equation theorem `NumberField.finite_setOf_sum_mem_eq_one` of
[Subspace-Theorems](https://github.com/rwst/Subspace-Theorems) (Ralf
Stephan, commit `e345643`, Apache-2.0) to the field of rationals and treats
zero coefficients directly. The files of that library which this proof
imports are included in `ArithmeticHeights/` and `DiophantineApproximation/`
(see the README). The paper's quantitative bound is unnecessary.

The complex statement itself, `complexUnitEquationFiniteness`, is not proved
in Lean. It is kept as a definition and no theorem assumes it. Proving it
would need a specialization argument from finitely generated fields to
number fields, which this package does not use.

`unit_equation_obstruction` obtains infinitely many nondegenerate solutions
from any failure of (A) under finite prime support. The use of shortest
representations, the choice of group and coefficients and the recovery of
the multiplier are all part of the Lean proof.

## Antecedents

Jeffrey C. Lagarias asked in Conjecture B whether the set of 3-adic integers
\(x\) for which \(2^n x\) omits the digit 2 in base three for infinitely many
\(n \ge 0\) has Hausdorff dimension zero. Timofei Iuzhakov’s results on
exact omission (Theorem 1.1 and Corollary 6.2) precede the ternary
application here. His counting argument with shifts (Proposition 9.2)
is an antecedent of the method of separated digit windows. Neither work
enters the Lean proofs as an assumption. See the
[README bibliography](README.md#prior-work-and-antecedents).

For the circle problem, Blum and Epstein (as quoted by Badea and Grivaux)
treat Bernoulli Fourier coefficients. Johnson and Rudolph and Lindenstrauss,
Meiri and Peres give averaged results. None is a Lean hypothesis.

## Barriers

None.
