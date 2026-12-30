/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.RowFrequency
public import SignedPowerCriterionEquidistributionPositiveEntropy.Observed

/-!
# Conditioning on a finer label

An observation conditioned on a coarse label can be averaged in two stages.
The default probability on a null fiber also satisfies the identity.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {Ω α β : Type} [Fintype Ω] [Fintype β] {w : Ω → ℝ}

theorem tower_weight (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (u : Ω → β)
    (href : ∀ i j, u i = u j → f i = f j) (a : α) (t : Ω) :
    ∑ s, givenLabel w f a s * givenLabel w u (u s) t = givenLabel w f a t := by
  have hu : ∑ s, w s * givenLabel w u (u s) t = w t := by
    rw [← mass_transfer w u (fun b => givenLabel w u b t)]
    simp [mass_given hw]
  by_cases ha : labelMass w f a = 0
  · have e : givenLabel w f a = w := by ext; simp [givenLabel, ha]
    rw [e, hu]
  apply mul_left_cancel₀ ha
  rw [mul_sum, mass_given hw, ← hu]
  simp_rw [← mul_assoc, mass_given hw]
  all_goals
    split
    · rename_i ht
      apply sum_congr rfl
      intro s _
      by_cases h : f s = a
      · simp [h]
      have h' : u t ≠ u s := fun he => h ((href t s he).symm.trans ht)
      by_cases hm : labelMass w u (u s) = 0
      · have hz : w s = 0 := le_antisymm ((mass_ge hw u s).trans_eq hm) (hw s)
        simp [hz]
      simp [h, givenLabel, hm, h']
    · rename_i ht
      apply sum_eq_zero
      intro s _
      by_cases h : f s = a
      · have h' : u t ≠ u s := fun he => ht ((href t s he).trans h)
        by_cases hm : labelMass w u (u s) = 0
        · have hz : w s = 0 := le_antisymm ((mass_ge hw u s).trans_eq hm) (hw s)
          simp [hz]
        simp [givenLabel, hm, h']
      simp [h]

theorem tower_complex (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (u : Ω → β)
    (href : ∀ i j, u i = u j → f i = f j) (a : α) (z : Ω → ℂ) :
    ∑ s, (givenLabel w f a s : ℂ) * (∑ t, (givenLabel w u (u s) t : ℂ) * z t) =
      ∑ t, (givenLabel w f a t : ℂ) * z t := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, tower_weight hw f u href]

theorem mean_norm_le {v : Ω → ℝ} (hv : ∀ t, 0 ≤ v t) (hs : ∑ t, v t = 1)
    (z : Ω → ℂ) (hz : ∀ t, ‖z t‖ ≤ 1) : ‖∑ t, (v t : ℂ) * z t‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) hs.le)
  intro t _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv t)]
  exact mul_le_of_le_one_right (hv t) (hz t)

end SignedPowerCriterionEquidistributionPositiveEntropy
