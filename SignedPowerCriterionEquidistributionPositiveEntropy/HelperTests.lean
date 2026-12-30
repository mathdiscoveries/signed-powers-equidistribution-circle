/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Assembly
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Tests of auxiliary definitions

These examples exercise signed summands, binary coding, windows, finite laws,
conditional draws and circle representatives. The infinite range lemma supplies
the common family for the examples in Sanity.
-/

public section

namespace SignedPowerCriterionEquidistributionPositiveEntropy.Sanity

open Filter MeasureTheory
open scoped Classical ENNReal

theorem powers_infinite : (Set.range (fun n : ℕ => (2 : ℕ) ^ n)).Infinite :=
  Set.infinite_range_of_injective (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective

theorem summand_negative : summand 3 2 true = -9 := by decide

theorem summand_not_negative : summand 3 2 false ≠ -9 := by decide

theorem radix_zero : radix 3 (fun _ => 0) = 0 := by simp [radix]

theorem radix_ne_one : radix 3 (fun _ => 0) ≠ 1 := by rw [radix_zero]; norm_num

theorem readBit_zero : readBit 3 0 = 0 := by
  have h := readBit_radix (p := 3) (x := fun _ => 0) ⟨0,rfl⟩
  rw [radix_zero] at h
  simpa using h

theorem readBit_ne_one : readBit 3 0 ≠ 1 := by rw [readBit_zero]; decide

theorem prefixCost_all : prefixCost (Set.univ : Set (Fin 1 → Fin 3)) 2 0 = 0 := by
  simp [prefixCost]

theorem prefixCost_none : prefixCost (∅ : Set (Fin 1 → Fin 3)) 2 0 ≠ 0 := by
  norm_num [prefixCost]

theorem window_zero : window 1 2 (0 : PadicInt 3) = 0 := by simp [window]

theorem window_ne_one : window 1 2 (0 : PadicInt 3) ≠ 1 := by
  rw [window_zero]
  decide

theorem mass_one : labelMass (fun _ : Unit => 1) id () = 1 := by simp [labelMass]

theorem mass_not_zero : labelMass (fun _ : Unit => 1) id () ≠ 0 := by rw [mass_one]; norm_num

theorem given_one : givenLabel (fun _ : Unit => 1) id () () = 1 := by
  simp [givenLabel, mass_one]

theorem given_not_zero : givenLabel (fun _ : Unit => 1) id () () ≠ 0 := by rw [given_one]; norm_num

theorem entropy_single : labelEntropy 3 (fun _ : Unit => 1) id = 0 := by
  simp [labelEntropy, labelMass]

theorem entropy_single_ne_one : labelEntropy 3 (fun _ : Unit => 1) id ≠ 1 := by
  rw [entropy_single]
  norm_num

theorem info_zero : windowInfo (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3)) 1 0 id = 0 := by
  simp [windowInfo]

theorem info_ne_one : windowInfo (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3)) 1 0 id ≠ 1 := by
  rw [info_zero]
  norm_num

theorem good_one : goodPrefix (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3)) 0 1 0 () = 1 := by
  simp [goodPrefix, givenLabel, labelEntropy, labelMass]

theorem good_ne_zero : goodPrefix (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3)) 0 1 0 () ≠ 0 :=
  by rw [good_one]; norm_num

theorem chance_one : goodChance (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3)) 0 0 1 0 () = 1 := by
  simp [goodChance, good_one, givenLabel, labelMass]

theorem chance_ne_zero : goodChance (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3)) 0 0 1 0 () ≠ 0 := by
  rw [chance_one]
  norm_num

theorem mean_one : windowMean (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3))
    0 1 1 (fun _ => 1) 0 = 1 := by
  simp [windowMean, givenLabel, labelMass]

theorem mean_ne_zero : windowMean (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3))
    0 1 1 (fun _ => 1) 0 ≠ 0 := by rw [mean_one]; norm_num

theorem other_one : otherFactors (q := 1) (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3))
    (fun _ : Fin 1 => 0) (fun _ => 1) (fun _ _ => 1) 0 0 () = 1 := by
  simp [otherFactors, Finset.univ_unique, Fin.default_eq_zero]

theorem other_ne_zero : otherFactors (q := 1) (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3))
    (fun _ : Fin 1 => 0) (fun _ => 1) (fun _ _ => 1) 0 0 () ≠ 0 := by rw [other_one]; norm_num

theorem draw_one : draw (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3))
    (fun _ : Fin 1 => 0) 1 (fun _ => 1) 0 () (fourier 0) = 1 :=
  draw_zero_frequency (by simp) _ _ _ _ _ _

theorem draw_ne_zero : draw (fun _ : Unit => 1) (fun _ => (0 : PadicInt 3))
    (fun _ : Fin 1 => 0) 1 (fun _ => 1) 0 () (fourier 0) ≠ 0 := by rw [draw_one]; norm_num

theorem cell_all : cellCost (p := 3) (d := 1) Set.univ 1 0 = 0 := by simp [cellCost]

theorem cell_all_ne : cellCost (p := 3) (d := 1) Set.univ 1 0 ≠ 1 := by
  rw [cell_all]
  norm_num

theorem rep_zero : rep (0 : UnitAddCircle) = 0 := by
  have h : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0+1) := by simp
  simpa [rep] using congrArg Subtype.val (AddCircle.equivIco_coe_eq h)

theorem rep_zero_ne : rep 0 ≠ 1 := by rw [rep_zero]; norm_num

theorem index_zero : digitIndex 3 1 0 = 0 := by simp [digitIndex,rep_zero]

theorem index_zero_ne : digitIndex 3 1 0 ≠ 1 := by rw [index_zero]; decide

theorem cylinder_zero : cylinderIndex 3 1 0 = 0 := Fin.ext index_zero

theorem cylinder_zero_ne : cylinderIndex 3 1 0 ≠ 1 := by rw [cylinder_zero]; decide

end SignedPowerCriterionEquidistributionPositiveEntropy.Sanity
