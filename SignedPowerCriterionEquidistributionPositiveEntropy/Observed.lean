/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Chain

/-!
# Resampling one observed window

Apply the prefix estimate to the actual joint law of a prefix,
the next window and an observation of future positions. The second
expectation keeps the original prefix and replaces the window with
a conditionally independent draw.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    {p : ℝ} {w : Ω → ℝ}

theorem complex_transfer (w : Ω → ℝ) (f : Ω → α) (u : α → ℂ) :
    ∑ a, (labelMass w f a : ℂ) * u a = ∑ i, (w i : ℂ) * u (f i) := by
  unfold labelMass
  simp_rw [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (f i)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem replace_observation (hp : 1 < p) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (f : Ω → α) (g : Ω → β) (u : Ω → γ)
    (φ : α → β × γ → ℂ) (hφ : ∀ a z, ‖φ a z‖ ≤ 1) :
    ‖(∑ i, (w i : ℂ) * φ (f i) (g i,u i)) -
       ∑ i, (w i : ℂ) * ∑ b, (labelMass (givenLabel w f (f i)) g b : ℂ) * φ (f i) (b,u i)‖ ≤
      2 * Real.sqrt (Real.log p *
        ((labelEntropy p w (fun i => (f i,u i)) - labelEntropy p w f) -
          (labelEntropy p w (fun i => ((f i,g i),u i)) - labelEntropy p w (fun i => (f i,g i))))) := by
  let a := fun r => labelMass (givenLabel w f r) g
  let b := fun r s => labelMass (givenLabel (givenLabel w f r) g s) u
  let c := fun r => labelMass (givenLabel w f r) u
  have h := prefix_replacement hp _ (mass_nonneg hw f) (mass_sum hs f) a b c
    (fun r => mass_nonneg (given_nonneg hw f r) g) (fun r => mass_sum (given_sum hs f r) g)
    (fun r s => mass_nonneg (given_nonneg (given_nonneg hw f r) g s) u)
    (fun r s => mass_sum (given_sum (given_sum hs f r) g s) u)
    (fun r => mass_mixture (given_nonneg hw f r) g u) φ hφ
  have h1 :
      (∑ r, (labelMass w f r : ℂ) * ∑ z : β × γ,
        ((a r z.1 * b r z.1 z.2 : ℝ) : ℂ) * φ r z) =
      ∑ i, (w i : ℂ) * φ (f i) (g i,u i) := by
    rw [← complex_transfer w (fun i => (f i,g i,u i)) (fun r => φ r.1 r.2),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ⟨s,t⟩ _ => ?_
    unfold a b
    simp only [mass_pair (given_nonneg hw f r), ← mul_assoc, ← Complex.ofReal_mul,
      mass_pair hw]
  have h2 :
      (∑ r, (labelMass w f r : ℂ) * ∑ z : β × γ,
        ((a r z.1 * c r z.2 : ℝ) : ℂ) * φ r z) =
      ∑ i, (w i : ℂ) * ∑ s, (a (f i) s : ℂ) * φ (f i) (s,u i) := by
    rw [← complex_transfer w (fun i => (f i,u i))
      (fun r => ∑ s, (a r.1 s : ℂ) * φ r.1 (s,r.2)), Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, sum_comm, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold c
    rw [← mass_pair hw f u]
    push_cast
    ring
  have h3 : (∑ r, labelMass w f r * ∑ s, a r s * (-(∑ t, b r s t * Real.logb p (b r s t)))) =
      labelEntropy p w (fun i => ((f i,g i),u i)) - labelEntropy p w (fun i => (f i,g i)) := by
    have he := entropy_congr p w (f := fun i => ((f i,g i),u i))
      (g := fun i => (f i,g i,u i)) (fun _ _ => by simp [and_assoc])
    rw [he, ← sub_sub_sub_cancel_right _ _ (labelEntropy p w f),
      entropy_chain p hw, entropy_chain p hw, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_sub, entropy_chain p (given_nonneg hw f r)]
    unfold a b
    simp_rw [label_entropy_eq p _ u]
  rw [h1,h2,h3] at h
  rw [entropy_chain p hw f u]
  simp_rw [label_entropy_eq p (givenLabel w f _) u]
  exact h

end SignedPowerCriterionEquidistributionPositiveEntropy
