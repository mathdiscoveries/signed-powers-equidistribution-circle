/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Blocks

/-!
# Frequencies at a fixed offset

Apply the strong law to the indicator of a forbidden word. For each
offset, successive starts are spaced by the word length.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open ProbabilityTheory
variable {p m d : ℕ} [hp : Fact p.Prime]
variable [MeasurableSpace (PadicInt p)] [BorelSpace (PadicInt p)]
variable (μ : Measure (PadicInt p)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

theorem disjoint_frequency (hm : Nat.Coprime m p) (_hd : 0 < d)
    (W : Set (Fin d → Fin p)) (r : ℕ) :
    ∀ᵐ x ∂μ, Tendsto (fun k : ℕ =>
      (∑ j ∈ Finset.range k, if (fun i : Fin d => digit p (m * x) (j*d+r+i.val)) ∉ W
        then (1 : ℝ) else 0) / k) atTop (𝓝 (uniformCost p W)) := by
  let Y (j : ℕ) (x : PadicInt p) (i : Fin d) := digit p (m * x) (j*d+r+i.val)
  have hY (j) : Measurable (Y j) := Measurable.of_eval fun i => measured_digit hm (j*d+r+i.val)
  let g : (Fin d → Fin p) → ℝ := Wᶜ.indicator 1
  have hg : Measurable g := measurable_of_finite _
  let X (j : ℕ) := g ∘ Y j
  have hdist (j) : IdentDistrib (X j) (X 0) μ μ := by
    have h : IdentDistrib (Y j) (Y 0) μ μ :=
      ⟨(hY j).aemeasurable, (hY 0).aemeasurable, (word_law μ hm _ d).trans
        (word_law μ hm _ d).symm⟩
    exact h.comp hg
  have hind (i j : ℕ) (hij : i < j) : IndepFun (X i) (X j) μ := by
    have hle : i*d+r+d ≤ j*d+r := by
      have h := Nat.mul_le_mul_right d hij
      rw [Nat.succ_mul] at h
      omega
    exact (independent_words μ hm hle).comp hg hg
  have hW : MeasurableSet W := W.toFinite.measurableSet
  have hx : X 0 = ((Y 0) ⁻¹' W)ᶜ.indicator (1 : PadicInt p → ℝ) := by
    ext x
    simp [X, g, Set.indicator]
  have hint : Integrable (X 0) μ := by
    rw [hx]
    exact (integrable_const _).indicator ((hY 0) hW).compl
  have hexp : (∫ x, X 0 x ∂μ) = uniformCost p W := by
    rw [hx, integral_indicator_one ((hY 0) hW).compl, probReal_compl_eq_one_sub ((hY 0) hW),
      Measure.real, ← Measure.map_apply (hY 0) hW, show μ.map (Y 0) = uniformOn Set.univ from
        word_law μ hm _ d, uniformOn_univ, Measure.count_apply_finite W W.toFinite]
    rw [uniformCost, Set.ncard_eq_toFinset_card W W.toFinite]
    simp [ENNReal.toReal_div]
  have ht := strong_law_ae_real X hint (fun {i j} hij => by
    rcases lt_or_gt_of_ne hij with h|h
    · exact hind i j h
    · exact (hind j i h).symm) hdist
  rw [hexp] at ht
  simpa only [X, g, Y, Function.comp_apply, Set.indicator, Set.mem_compl_iff, Pi.one_apply] using ht

end SignedPowerCriterionEquidistributionPositiveEntropy
