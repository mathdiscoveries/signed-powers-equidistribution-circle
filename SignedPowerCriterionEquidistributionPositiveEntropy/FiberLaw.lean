/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.FiniteLaw
public import SignedPowerCriterionEquidistributionPositiveEntropy.Divergence

/-!
# Finite laws of measurable observations

Regrouping fibers transfers probabilities to a finite sample space.
Relative entropy bounds the information of any label recovered from a code.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {X Ω α : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Fintype Ω] {f : X → Ω}

theorem fiber_sum (μ : Measure X) [IsProbabilityMeasure μ]
    (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) :
    ∑ i, μ.real (f ⁻¹' {i}) = 1 := by
  rw [sum_measureReal_preimage_singleton _ (fun i _ => hf i)]
  simp

theorem fiber_event (μ : Measure X) [IsProbabilityMeasure μ]
    (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (P : Ω → Prop) [DecidablePred P] :
    ∑ i, (if P i then μ.real (f ⁻¹' {i}) else 0) = μ.real {x | P (f x)} := by
  rw [← sum_filter, sum_measureReal_preimage_singleton _ (fun i _ => hf i)]
  congr 1
  ext
  simp

theorem entropy_code {p : ℝ} (hp : 1 < p) (hf : ∀ a, MeasurableSet (f ⁻¹' {a}))
    [Fintype α] (g : X → α) (hr : ∀ x y, f x = f y → g x = g y)
    (Q : Ω → ℝ) (hq : ∀ i, 0 < Q i) (hs : ∑ i, Q i = 1) :
    (∑ a, -(μ.real (g ⁻¹' {a}) * Real.logb p (μ.real (g ⁻¹' {a})))) ≤
      ∑ i, μ.real (f ⁻¹' {i}) * -Real.logb p (Q i) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let u (i : Ω) := if h : ∃ x, f x = i then g h.choose else g (Classical.arbitrary X)
  have hu (x : X) : u (f x) = g x := by
    have h : ∃ y, f y = f x := ⟨x,rfl⟩
    simp only [u, dite_eq_left h]
    exact hr _ _ h.choose_spec
  let w (i : Ω) := μ.real (f ⁻¹' {i})
  have hw (i : Ω) : 0 ≤ w i := measureReal_nonneg
  have hm (a : α) : μ.real (g ⁻¹' {a}) = labelMass w u a := by
    unfold labelMass w
    rw [fiber_event μ hf (fun i => u i = a)]
    simp only [hu]
    rfl
  have hd := divergence_nonneg hp w Q hw (fun i => (hq i).le) (fiber_sum μ hf) hs
    (fun i _ => hq i)
  have he (i : Ω) : w i * Real.logb p (w i / Q i) =
      w i * Real.logb p (w i) - w i * Real.logb p (Q i) := by
    by_cases h : w i = 0
    · simp [h]
    rw [Real.logb_div h (hq i).ne', mul_sub]
  simp_rw [he] at hd
  rw [sum_sub_distrib] at hd
  simp_rw [hm, mul_neg]
  rw [sum_neg_distrib, ← label_entropy_eq, labelEntropy, sum_neg_distrib, neg_le_neg_iff]
  refine (sub_nonneg.mp hd).trans (sum_le_sum fun i _ => ?_)
  by_cases h : w i = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le hp ((hw i).lt_of_ne (Ne.symm h)) (mass_ge hw u i)) (hw i)

end SignedPowerCriterionEquidistributionPositiveEntropy
