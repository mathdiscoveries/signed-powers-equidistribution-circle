/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.FiniteLaw

/-!
# Conditioning and residual entropy

The entropy difference for a pair is the mean entropy within its
fibers. Conditioning inside each fiber gives the monotonicity needed
to sample a superset of future positions.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    {p : ℝ} {w : Ω → ℝ}

theorem entropy_chain (p : ℝ) (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (g : Ω → β) :
    labelEntropy p w (fun i => (f i,g i)) - labelEntropy p w f =
      ∑ a, labelMass w f a * labelEntropy p (givenLabel w f a) g := by
  rw [label_entropy_eq, label_entropy_eq, Fintype.sum_prod_type]
  simp_rw [label_entropy_eq p (givenLabel w f _) g]
  rw [neg_sub_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  let A := labelMass w f a
  let b := labelMass (givenLabel w f a) g
  have he (j : β) : labelMass w (fun i => (f i,g i)) (a,j) *
      Real.logb p (labelMass w (fun i => (f i,g i)) (a,j)) =
      labelMass w (fun i => (f i,g i)) (a,j) * Real.logb p A +
      A * (b j * Real.logb p (b j)) := by
    rw [← mass_pair hw]
    change A * b j * _ = A * b j * _ + _
    by_cases hA : A = 0
    · simp [hA]
    by_cases h : b j = 0
    · simp [h]
    rw [Real.logb_mul hA h]
    ring
  have hsum : ∑ j, labelMass w (fun i => (f i,g i)) (a,j) = A := by
    unfold labelMass
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : f i = a <;> simp [h]
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, hsum, ← mul_sum]
  change A * _ - (A * _ + A * ∑ j, b j * Real.logb p (b j)) =
    A * -(∑ j, b j * Real.logb p (b j))
  ring

theorem entropy_conditioning (hp : 1 < p) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (f : Ω → α) (g : Ω → β) :
    labelEntropy p w (fun i => (f i,g i)) - labelEntropy p w f ≤ labelEntropy p w g := by
  rw [entropy_chain p hw, label_entropy_eq p w g]
  simp_rw [label_entropy_eq p (givenLabel w f _) g]
  exact mixture_entropy hp (mass_nonneg hw f) (mass_sum hs f)
    (fun a => mass_nonneg (given_nonneg hw f a) g) (fun _ => mass_sum (given_sum hs _ _) _)
    (mass_mixture hw f g)

theorem entropy_refine (hp : 1 < p) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (f : Ω → α) (g : Ω → β) (u : Ω → γ) (h : ∀ i j, g i = g j → f i = f j) :
    labelEntropy p w (fun i => (g i,u i)) - labelEntropy p w g ≤
      labelEntropy p w (fun i => (f i,u i)) - labelEntropy p w f := by
  have he : labelEntropy p w (fun i => (g i,u i)) =
      labelEntropy p w (fun i => (f i,g i,u i)) :=
    entropy_congr p w (fun i j => by simp only [Prod.mk.injEq]; exact
      ⟨fun hh => ⟨h i j hh.1, hh⟩, And.right⟩)
  have hf : labelEntropy p w g = labelEntropy p w (fun i => (f i,g i)) :=
    entropy_congr p w (fun i j => by simp only [Prod.mk.injEq]; exact
      ⟨fun hh => ⟨h i j hh, hh⟩, And.right⟩)
  rw [he, hf, ← sub_sub_sub_cancel_right _ _ (labelEntropy p w f),
    entropy_chain p hw, entropy_chain p hw, entropy_chain p hw, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (entropy_conditioning hp (given_nonneg hw f a) (given_sum hs f a) g u)
    (mass_nonneg hw f a)

theorem entropy_extend (hp : 1 < p) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (f : Ω → α) (g : Ω → β) :
    labelEntropy p w f ≤ labelEntropy p w (fun i => (f i,g i)) := by
  rw [← sub_nonneg, entropy_chain p hw]
  exact sum_nonneg fun a _ => mul_nonneg (mass_nonneg hw f a)
    (entropy_nonneg hp (given_nonneg hw f a) (given_sum hs f a) g)

omit [Fintype α] [Fintype β] [Fintype γ] in
/-- The information in a window about the future is also the reduction
in the entropy of that window when given the future. -/
theorem exchange_drop (p : ℝ) (w : Ω → ℝ) (f : Ω → α) (g : Ω → β) (u : Ω → γ) :
    (labelEntropy p w (fun i => (f i,u i)) - labelEntropy p w f) -
      (labelEntropy p w (fun i => ((f i,g i),u i)) - labelEntropy p w (fun i => (f i,g i))) =
    (labelEntropy p w (fun i => (f i,g i)) - labelEntropy p w f) -
      (labelEntropy p w (fun i => ((f i,u i),g i)) - labelEntropy p w (fun i => (f i,u i))) := by
  rw [entropy_congr p w (f := fun i => ((f i,g i),u i))
    (g := fun i => ((f i,u i),g i)) (fun _ _ => by simp [and_assoc, and_left_comm, and_comm])]
  ring

end SignedPowerCriterionEquidistributionPositiveEntropy
