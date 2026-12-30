/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Analysis.Complex.Basic
public import DiophantineApproximation.UnitEquationSeveral

/-!
# The arithmetic input

Section 10 of the paper (Section 9 of proof.md) cites Theorem 1.1 of
Evertse, Schlickewei and Schmidt (2002).
It needs only finiteness for nondegenerate solutions with rational
coefficients and coordinates in a finitely generated subgroup of the
rational units. Here we prove that case,
including zero coefficients and a single variable, from the number-field unit
equation theorem `NumberField.finite_setOf_sum_mem_eq_one` of
Subspace-Theorems (Ralf Stephan, Apache-2.0), applied to the field of
rationals. The complex statement `complexUnitEquationFiniteness` is kept for
reference; no theorem here assumes it.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open scoped Classical ENNReal Topology


/-- The finiteness conclusion of Theorem 1.1 of Evertse, Schlickewei and Schmidt
for finitely generated subgroups of the complex torus in at least two variables.
Nondegeneracy excludes every nonempty vanishing subsum. -/
def complexUnitEquationFiniteness : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (Γ : Subgroup (Fin n → ℂˣ)), Γ.FG →
    ∀ a : Fin n → ℂ, (∀ i, a i ≠ 0) →
      {x : Fin n → ℂˣ | x ∈ Γ ∧ (∑ i, a i * (x i : ℂ)) = 1 ∧
        ∀ I : Finset (Fin n), I.Nonempty → (∑ i ∈ I, a i * (x i : ℂ)) ≠ 0}.Finite

/-- Finiteness of nondegenerate solutions of a rational unit equation whose
unknowns lie in a finitely generated subgroup of the rational units. -/
theorem rational_unit_finiteness
    (n : ℕ) (G : Finset ℚˣ) (a : Fin (n+1) → ℚ) :
    {x : Fin (n+1) → ℚˣ | (∀ i, x i ∈ Subgroup.closure (G : Set ℚˣ)) ∧
      (∑ i, a i * (x i : ℚ)) = 1 ∧
      ∀ I : Finset (Fin (n+1)), I.Nonempty → (∑ i ∈ I, a i * (x i : ℚ)) ≠ 0}.Finite := by
  by_cases ha : ∀ i, a i ≠ 0
  · have hfg : (Subgroup.closure (G : Set ℚˣ)).FG :=
      (Subgroup.fg_iff _).mpr ⟨_, rfl, G.finite_toSet⟩
    refine (NumberField.finite_setOf_sum_mem_eq_one (K := ℚ) _ hfg
      (fun i => Units.mk0 (a i) (ha i))).subset ?_
    rintro x ⟨hx, h1, h2⟩
    exact ⟨hx, by simpa using h1, fun I hI => by simpa using h2 I hI⟩
  · push Not at ha
    obtain ⟨i,hi⟩ := ha
    apply Set.finite_empty.subset
    rintro x ⟨_,_,hx⟩
    exact (hx {i} (by simp) (by simp [hi])).elim

end SignedPowerCriterionEquidistributionPositiveEntropy
