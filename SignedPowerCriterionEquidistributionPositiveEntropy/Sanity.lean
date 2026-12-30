/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Assembly
public import SignedPowerCriterionEquidistributionPositiveEntropy.HelperTests
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Tests for the signed-power criterion

The powers of two at p = 3 witness the hypotheses on p and M. The frequency
tests distinguish a constant accepted word from a forbidden one and
check what happens when the available shifts are empty.
-/

public section

namespace SignedPowerCriterionEquidistributionPositiveEntropy.Sanity

open Filter MeasureTheory
open scoped Classical ENNReal

theorem signedPowerCriterion_nonvacuous :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ M : Set ℕ, ∃ _ : M.Infinite,
      ∃ _ : ∀ m ∈ M, 0 < m ∧ Nat.Coprime m p, True := by
  refine ⟨3, inferInstance, _, powers_infinite, ?_, trivial⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨pow_pos (by decide) _, (by decide : Nat.Coprime 2 3).pow_left n⟩

theorem signedPowerEquivalences_nonvacuous :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ M : Set ℕ, ∃ _ : M.Infinite,
      ∃ _ : ∀ m ∈ M, 0 < m ∧ Nat.Coprime m p, True :=
  signedPowerCriterion_nonvacuous

theorem empty_sum : signedPowerWeight 3 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le ⟨fun _ => 0, fun _ => false, by simp⟩

theorem negative_unit : signedPowerWeight 3 (-1) ≠ 0 := by
  let S : Set ℕ := {r | ∃ (e : Fin r → ℕ) (neg : Fin r → Bool),
    (∑ i, if neg i then -((3 : ℤ) ^ e i) else (3 : ℤ) ^ e i) = -1}
  have h : S.Nonempty := ⟨1, fun _ => 0, fun _ => true, by simp⟩
  intro h0
  have hz : 0 ∈ S := (show sInf S = 0 from h0) ▸ Nat.sInf_mem h
  obtain ⟨e, neg, he⟩ := hz
  simp at he

theorem map_one : timesMap 1 = id := by
  funext z
  simp [timesMap]

theorem map_half_ne_zero :
    timesMap 1 (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ)) ≠ 0 := by
  rw [map_one, id_eq, Ne, AddCircle.coe_eq_zero_of_pos_iff (1 : ℝ) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)]
  rintro ⟨n, hn⟩
  rw [nsmul_eq_mul, mul_one] at hn
  have hlt : (n : ℝ) < 1 := by rw [hn]; norm_num
  have : n < 1 := by exact_mod_cast hlt
  norm_num [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ this)] at hn

theorem haar_mass : circleLebesgue.toMeasure Set.univ = 1 := measure_univ

theorem haar_ne_point : circleLebesgue.toMeasure ≠ Measure.dirac 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let S := ({0} : Set (AddCircle (1 : ℝ)))ᶜ
  have hs : S.Nonempty := ⟨_, map_half_ne_zero⟩
  have hpos : 0 < circleLebesgue.toMeasure S := by
    change 0 < (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) S
    exact isClosed_singleton.isOpen_compl.measure_pos _ hs
  intro h
  rw [h, Measure.dirac_apply, Set.indicator_of_notMem (show 0 ∉ S by simp [S])] at hpos
  exact lt_irrefl _ hpos

theorem identity_law : timesPushforward 1 circleLebesgue = circleLebesgue := by
  apply Subtype.ext
  change circleLebesgue.toMeasure.map (timesMap 1) = circleLebesgue.toMeasure
  rw [map_one, Measure.map_id]

theorem identity_law_ne_point :
    (timesPushforward 1 circleLebesgue).toMeasure ≠ Measure.dirac 0 :=
  identity_law.symm ▸ haar_ne_point

theorem point_entropy :
    entropyBase 3 (timesMap 3) (Measure.dirac 0).toProbabilityMeasure = 0 := by
  apply le_antisymm _ bot_le
  refine iSup_le fun k => iSup_le fun f => iSup_le fun _ => iInf_le_of_le 0 ?_
  have hz (S : Set (AddCircle (1 : ℝ))) :
      -((Measure.dirac 0).real S * Real.logb 3 ((Measure.dirac 0).real S)) = 0 := by
    rcases Measure.dirac_apply_eq_zero_or_one (a := (0 : AddCircle (1 : ℝ))) (s := S) with h|h <;>
      simp [measureReal_def, h]
  simp only [Measure.toProbabilityMeasure, ProbabilityMeasure.toMeasure, Nat.cast_ofNat,
    hz, Finset.sum_const_zero, zero_div, ENNReal.ofReal_zero]
  exact le_rfl

theorem point_entropy_ne_one :
    entropyBase 3 (timesMap 3) (Measure.dirac 0).toProbabilityMeasure ≠ 1 := by
  rw [point_entropy]
  exact zero_ne_one

theorem zero_digit (j : ℕ) : digit 3 0 j = 0 := by
  apply Fin.ext
  simp [digit]

theorem digit_ne_two : digit 3 0 2 ≠ 2 := by
  rw [zero_digit]
  decide

theorem diagonal_zero : (fun _ => 0) ∈ diagonalPairs 3 := rfl

theorem off_diagonal : (fun i => if i = 0 then (0 : Fin 3) else 1) ∉ diagonalPairs 3 := by
  change (0 : Fin 3) ≠ 1
  decide

theorem uniform_singleton :
    uniformCost 3 ({fun _ : Fin 1 => (0 : Fin 3)} : Set (Fin 1 → Fin 3)) = 2 / 3 := by
  norm_num [uniformCost]

theorem uniform_singleton_ne_zero :
    uniformCost 3 ({fun _ : Fin 1 => (0 : Fin 3)} : Set (Fin 1 → Fin 3)) ≠ 0 := by
  rw [uniform_singleton]
  norm_num

theorem diagonal_minimum : minCycleCost 3 (diagonalPairs 3) = 0 := by
  unfold minCycleCost
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨0, fun _ => 0, by simp [diagonal_zero]⟩
  · rintro _ ⟨n, w, rfl⟩
    positivity

theorem diagonal_minimum_ne_one : minCycleCost 3 (diagonalPairs 3) ≠ 1 := by
  rw [diagonal_minimum]
  exact zero_ne_one

theorem zero_cost : upperCost 3 (diagonalPairs 3) 0 = 0 := by
  simp [upperCost, zero_digit, diagonal_zero, limsup_const]

theorem forbidden_zero_cost :
    upperCost 3 {w : Fin 1 → Fin 3 | w 0 = 1} 0 = 1 := by
  unfold upperCost
  refine (limsup_congr (v := fun _ => (1 : ℝ)) ?_).trans (limsup_const _)
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp [zero_digit, show (0 : Fin 3) ≠ 1 by decide, hN.ne']

theorem forbidden_zero_not_free :
    ¬ upperCost 3 {w : Fin 1 → Fin 3 | w 0 = 1} 0 ≤ 0 := by
  rw [forbidden_zero_cost]
  exact not_le_of_gt one_pos

theorem zero_visits_all :
    0 ∈ visitsAll 3 (Set.range (fun n : ℕ => (2 : ℕ) ^ n)) (diagonalPairs 3) 0 := by
  simp [visitsAll, zero_cost]

theorem zero_visits_inf :
    0 ∈ visitsInf 3 (Set.range (fun n : ℕ => (2 : ℕ) ^ n)) (diagonalPairs 3) 0 := by
  simp [visitsInf, zero_cost]
  exact powers_infinite

theorem zero_fails_all :
    0 ∉ visitsAll 3 {1} {w : Fin 1 → Fin 3 | w 0 = 1} 0 := by
  simp [visitsAll, forbidden_zero_cost]

theorem zero_fails_inf :
    0 ∉ visitsInf 3 (Set.range (fun n : ℕ => (2 : ℕ) ^ n)) {w : Fin 1 → Fin 3 | w 0 = 1} 0 := by
  simp [visitsInf, forbidden_zero_cost, not_le.mpr (zero_lt_one : (0 : ℝ) < 1)]

theorem zero_shift :
    0 ∈ shiftedVisitsInf 3 (Set.range (fun n : ℕ => (2 : ℕ) ^ n)) (diagonalPairs 3) 0
      (fun _ => {0}) := by
  simp [shiftedVisitsInf, zero_cost]
  exact powers_infinite

theorem no_shift_available :
    0 ∉ shiftedVisitsInf 3 (Set.range (fun n : ℕ => (2 : ℕ) ^ n)) (diagonalPairs 3) 0
      (fun _ => ∅) := by
  simp [shiftedVisitsInf]

theorem singleton_box : upperBoxDim ({0} : Set (PadicInt 3)) = 0 := by
  simp [upperBoxDim, limsup_const]

theorem singleton_box_ne_one : upperBoxDim ({0} : Set (PadicInt 3)) ≠ 1 := by
  rw [singleton_box]
  exact zero_ne_one

theorem singleton_packing : packingDim ({0} : Set (PadicInt 3)) = 0 := by
  apply le_antisymm _ bot_le
  refine iInf_le_of_le (fun _ => {0}) (iInf_le_of_le (by simp) ?_)
  simp [singleton_box]

theorem singleton_packing_ne_one : packingDim ({0} : Set (PadicInt 3)) ≠ 1 := by
  rw [singleton_packing]
  exact zero_ne_one

end SignedPowerCriterionEquidistributionPositiveEntropy.Sanity
