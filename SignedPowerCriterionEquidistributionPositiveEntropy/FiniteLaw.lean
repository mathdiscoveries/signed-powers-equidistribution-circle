/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Replacement
public import SignedPowerCriterionEquidistributionPositiveEntropy.Sliding

/-!
# Finite observations and conditioning

Use the original probability vector at null fibers. Its coefficient in
every disintegration is zero, and the conditional weights are probability
vectors even there.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {Ω α β : Type} [Fintype Ω]

/-- Probability of a label under a finite law on the sample space. -/
def labelMass (w : Ω → ℝ) (f : Ω → α) (a : α) : ℝ :=
  ∑ i, if f i = a then w i else 0

/-- Conditional sample weights given a label, with the original law on null fibers. -/
def givenLabel (w : Ω → ℝ) (f : Ω → α) (a : α) (i : Ω) : ℝ :=
  if labelMass w f a = 0 then w i else (if f i = a then w i else 0) / labelMass w f a

/-- Base-p Shannon entropy of a finite observation of a weighted sample. -/
def labelEntropy (p : ℝ) (w : Ω → ℝ) (f : Ω → α) : ℝ :=
  -(∑ i, w i * Real.logb p (labelMass w f (f i)))

variable {w : Ω → ℝ}

theorem mass_nonneg (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (a : α) :
    0 ≤ labelMass w f a :=
  sum_nonneg (fun i _ => by split <;> simp [hw])

theorem mass_ge (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (i : Ω) :
    w i ≤ labelMass w f (f i) := by
  unfold labelMass
  simpa using (single_le_sum (s := univ) (f := fun j => if f j = f i then w j else 0)
    (fun j _ => by split <;> simp [hw]) (mem_univ i))

theorem mass_sum [Fintype α] (hs : ∑ i, w i = 1) (f : Ω → α) :
    ∑ a, labelMass w f a = 1 := by
  unfold labelMass
  rw [sum_comm]
  simpa using hs

theorem given_nonneg (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (a : α) (i : Ω) :
    0 ≤ givenLabel w f a i := by
  unfold givenLabel
  split
  · exact hw i
  · exact div_nonneg (by split <;> simp [hw]) (mass_nonneg hw f a)

theorem given_sum (hs : ∑ i, w i = 1) (f : Ω → α) (a : α) :
    ∑ i, givenLabel w f a i = 1 := by
  by_cases h : labelMass w f a = 0
  · simpa [givenLabel, h] using hs
  simp only [givenLabel, h, ↓reduceIte, ← sum_div]
  exact div_self h

theorem mass_given (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (a : α) (i : Ω) :
    labelMass w f a * givenLabel w f a i = if f i = a then w i else 0 := by
  unfold givenLabel
  split
  · next h =>
    rw [h, zero_mul]
    split
    · next hi =>
      rw [← hi] at h
      exact le_antisymm (hw _) ((mass_ge hw f i).trans_eq h)
    · rfl
  · next h => exact mul_div_cancel₀ _ h

theorem mass_pair (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (g : Ω → β) (a : α) (b : β) :
    labelMass w f a * labelMass (givenLabel w f a) g b =
      labelMass w (fun i => (f i, g i)) (a,b) := by
  unfold labelMass
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : g i = b
  · simp only [h, ↓reduceIte, Prod.mk.injEq, and_true]
    exact mass_given hw f a i
  · simp [h]

theorem mass_mixture [Fintype α] (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (g : Ω → β) (b : β) :
    ∑ a, labelMass w f a * labelMass (givenLabel w f a) g b = labelMass w g b := by
  simp_rw [mass_pair hw]
  unfold labelMass
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : g i = b <;> simp [h]

theorem mass_transfer [Fintype α] (w : Ω → ℝ) (f : Ω → α) (u : α → ℝ) :
    ∑ a, labelMass w f a * u a = ∑ i, w i * u (f i) := by
  unfold labelMass
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem label_entropy_eq [Fintype α] (p : ℝ) (w : Ω → ℝ) (f : Ω → α) :
    labelEntropy p w f = -(∑ a, labelMass w f a * Real.logb p (labelMass w f a)) :=
  congrArg Neg.neg (mass_transfer w f (fun a => Real.logb p (labelMass w f a))).symm

theorem entropy_congr (p : ℝ) (w : Ω → ℝ) {f : Ω → α} {g : Ω → β}
    (h : ∀ i j, f i = f j ↔ g i = g j) : labelEntropy p w f = labelEntropy p w g := by
  simp only [labelEntropy, labelMass, h]

theorem entropy_nonneg {p : ℝ} (hp : 1 < p) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (f : Ω → α) : 0 ≤ labelEntropy p w f := by
  apply neg_nonneg.mpr
  refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i)
    (Real.logb_nonpos hp (mass_nonneg hw _ _) ?_)
  unfold labelMass
  exact (sum_le_sum (fun j _ => by split <;> simp [hw])).trans_eq hs

end SignedPowerCriterionEquidistributionPositiveEntropy
