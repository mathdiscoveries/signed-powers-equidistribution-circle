/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Rotation
public import SignedPowerCriterionEquidistributionPositiveEntropy.Dimension

/-!
# Bounds for shifted and ordinary visits

The cycle threshold rules out visits below the minimum mean. Above the
uniform cost the proposed upper bound is the ambient dimension bound.
This file also compares ordinary visits with shifts by zero.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p d : ℕ} [Fact p.Prime] {W : Set (Fin d → Fin p)} {δ : ℝ} {M : Set ℕ}

theorem visits_subset (hM : M.Infinite) :
    visitsAll p M W δ ⊆ visitsInf p M W δ := by
  intro x hx
  exact hM.mono (fun m hm => ⟨hm, hx m hm⟩)

theorem singleton_shift (M : Set ℕ) (W : Set (Fin d → Fin p)) (δ : ℝ) :
    shiftedVisitsInf p M W δ (fun _ => {0}) = visitsInf p M W δ := by
  simp [shiftedVisitsInf, visitsInf]

theorem visits_empty (hd : 1 ≤ d) (hδ : δ < minCycleCost p W) (M : Set ℕ) :
    visitsInf p M W δ = ∅ := by
  rw [← singleton_shift]
  exact shifted_empty hd hδ _ _

theorem shifted_outer_ranges (hd : 1 ≤ d) (hW : W.Nonempty) (hW' : W ≠ Set.univ)
    (hδ : 0 ≤ δ) (hr : δ < minCycleCost p W ∨ uniformCost p W ≤ δ)
    (M : Set ℕ) (J : ℕ → Set (PadicInt p)) :
    let E := shiftedVisitsInf p M W δ J
    let c := minCycleCost p W
    let F := max 0 (min 1 ((δ - c) / (uniformCost p W - c)))
    (δ < c → E = ∅) ∧ dimH E ≤ ENNReal.ofReal F ∧ packingDim E ≤ ENNReal.ofReal F ∧
      F ≤ min 1 (δ / uniformCost p W) := by
  intro E c F
  have hu := cycle_lt_uniform hd hW hW'
  have hbound : packingDim E ≤ ENNReal.ofReal F := by
    rcases hr with h|h
    · rw [show E = ∅ from shifted_empty hd h M J, packing_empty]
      exact bot_le
    · have hf : F = 1 := by
        unfold F
        rw [min_eq_left ((one_le_div (sub_pos.mpr hu)).mpr (by linarith)),
          max_eq_right zero_le_one]
      rw [hf, ENNReal.ofReal_one]
      exact packing_le_one _
  exact ⟨fun h => shifted_empty hd h _ _, (dimH_le_packing _).trans hbound, hbound,
    budget_le_uniform hδ (cycle_nonneg W) hu⟩

theorem below_cycle (hd : 1 ≤ d) (hW : W.Nonempty) (hW' : W ≠ Set.univ)
    (hδ : δ < minCycleCost p W) (M : Set ℕ) :
    let c := minCycleCost p W
    let F := max 0 (min 1 ((δ - c) / (uniformCost p W - c)))
    dimH (visitsInf p M W δ) = ENNReal.ofReal F ∧
      packingDim (visitsInf p M W δ) = ENNReal.ofReal F := by
  intro c F
  have hf : F = 0 := max_eq_left (min_le_of_right_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ.le)
      (sub_nonneg.mpr (cycle_lt_uniform hd hW hW').le)))
  rw [hf, visits_empty hd hδ, packing_empty]
  simp

theorem diagonal_of_dimension (h : ∀ (d : ℕ) (W : Set (Fin d → Fin p)) (δ : ℝ),
    1 ≤ d → W.Nonempty → W ≠ Set.univ → (fun _ => 0) ∈ W → δ ∈ Set.Icc 0 1 →
    ∀ E ∈ ({visitsInf p M W δ, visitsAll p M W δ} : Set (Set (PadicInt p))),
      dimH E = ENNReal.ofReal (min 1 (δ / uniformCost p W)) ∧
      packingDim E = ENNReal.ofReal (min 1 (δ / uniformCost p W))) :
    ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      dimH (visitsInf p M (diagonalPairs p) δ) ≤
        ENNReal.ofReal (min 1 (δ / uniformCost p (diagonalPairs p))) := by
  intro δ hδ
  have hw : diagonalPairs p ≠ Set.univ := by
    let w : Fin 2 → Fin p := fun i => ⟨i.val, i.isLt.trans_le (Fact.out : p.Prime).two_le⟩
    intro he
    have he' : w ∈ diagonalPairs p := he.symm ▸ Set.mem_univ _
    exact absurd (congrArg Fin.val (show w 0 = w 1 from he')) ((by decide) : (0 : ℕ) ≠ 1)
  exact (h 2 (diagonalPairs p) δ (by decide) ⟨fun _ => 0, rfl⟩ hw rfl hδ _ (Set.mem_insert _ _)).1.le

end SignedPowerCriterionEquidistributionPositiveEntropy
