/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Averages
public import SignedPowerCriterionEquidistributionPositiveEntropy.Frequency
public import SignedPowerCriterionEquidistributionPositiveEntropy.Bounds

/-!
# The full dimension range

When the budget is at least the uniform cost, Haar almost every point
satisfies every multiplier constraint simultaneously. The mass estimate
gives dimension one for both visit sets.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open scoped NNReal
variable {p m d : ℕ} [Fact p.Prime] {M : Set ℕ} {W : Set (Fin d → Fin p)} {δ : ℝ}

section
variable [MeasurableSpace (PadicInt p)] [BorelSpace (PadicInt p)]
variable (μ : Measure (PadicInt p)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

theorem ae_cost (hm : Nat.Coprime m p) (hd : 0 < d) (W : Set (Fin d → Fin p)) :
    ∀ᵐ x ∂μ, upperCost p W (m * x) ≤ uniformCost p W := by
  filter_upwards [ae_all_iff.mpr (disjoint_frequency μ hm hd W)] with x hx
  let f (j : ℕ) := if (fun i : Fin d => digit p (m * x) (j + i.val)) ∉ W then (1 : ℝ) else 0
  have hf (j) : 0 ≤ f j := by unfold f; split <;> simp
  have h := overlapping_bound f hf hd (uniformCost p W) hx
  simpa only [upperCost, f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using h

theorem full_of_ae (E : Set (PadicInt p)) (hE : ∀ᵐ x ∂μ, x ∈ E) :
    dimH E = 1 ∧ packingDim E = 1 := by
  have hmass : μ E = 1 := by
    suffices E =ᵐ[μ] Set.univ by rw [measure_congr this, measure_univ]
    filter_upwards [hE] with x hx
    exact propext ⟨fun _ => trivial, fun _ => hx⟩
  have h := Measure.le_hausdorffMeasure 1 μ 1 zero_lt_one fun s _ => by
    rw [ENNReal.rpow_one]
    exact mass_le_ediam μ s
  have h' := h E
  rw [hmass] at h'
  have hl : 1 ≤ dimH E := by
    simpa using le_dimH_of_hausdorffMeasure_ne_zero (d := (1 : ℝ≥0))
      (s := E) (by simpa using (zero_lt_one.trans_le h').ne')
  exact ⟨le_antisymm ((dimH_le_packing E).trans (packing_le_one E)) hl,
    le_antisymm (packing_le_one E) (hl.trans (dimH_le_packing E))⟩

end

theorem full_visits (hM : M.Infinite) (hu : ∀ m ∈ M, Nat.Coprime m p)
    (hd : 1 ≤ d) (hδ : uniformCost p W ≤ δ) :
    ∀ E ∈ ({visitsInf p M W δ, visitsAll p M W δ} : Set (Set (PadicInt p))),
      dimH E = 1 ∧ packingDim E = 1 := by
  borelize (PadicInt p)
  let μ : Measure (PadicInt p) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  have ha : ∀ᵐ x ∂μ, x ∈ visitsAll p M W δ := by
    filter_upwards [ae_all_iff.mpr (fun m : M => ae_cost μ (hu m m.property) hd W)] with x hx
    exact fun m hm => (hx ⟨m, hm⟩).trans hδ
  rintro E (rfl|h)
  · exact full_of_ae μ _ (ha.mono fun _ hx => visits_subset hM hx)
  · rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ full_of_ae μ _ ha

theorem above_uniform (hM : M.Infinite) (hu : ∀ m ∈ M, Nat.Coprime m p)
    (hd : 1 ≤ d) (hW : W.Nonempty) (hW' : W ≠ Set.univ) (hδ : uniformCost p W ≤ δ) :
    let c := minCycleCost p W
    let F := max 0 (min 1 ((δ - c) / (uniformCost p W - c)))
    dimH (visitsInf p M W δ) = ENNReal.ofReal F ∧
      packingDim (visitsInf p M W δ) = ENNReal.ofReal F := by
  intro c F
  have hf : F = 1 := by
    unfold F
    rw [min_eq_left ((one_le_div (sub_pos.mpr (cycle_lt_uniform hd hW hW'))).mpr
      (by linarith)), max_eq_right zero_le_one]
  rw [hf, ENNReal.ofReal_one]
  exact full_visits hM hu hd hδ _ (Set.mem_insert _ _)

end SignedPowerCriterionEquidistributionPositiveEntropy
