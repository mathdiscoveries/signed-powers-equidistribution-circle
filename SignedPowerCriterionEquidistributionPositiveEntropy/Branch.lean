/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Definitions
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Expansion of a measurable inverse branch

Split the law by an event and compare the two image measures by Hahn
decomposition. Unless the event is recoverable from the image there is
a positive-measure region where each injective branch gains mass.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Set
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

private theorem branch_gain (ht : MeasurePreserving T μ μ) {B C : Set X}
    (hb : MeasurableSet B) (hc : MeasurableSet C)
    (h : ∀ t, MeasurableSet t → t ⊆ B →
      (μ.restrict C).map T t ≤ (μ.restrict Cᶜ).map T t)
    (A : Set X) (ha : MeasurableSet A) (hi : InjOn T A) :
    μ.real A + μ.real (A ∩ (C ∩ T ⁻¹' B)) ≤ μ.real (T '' A) := by
  let D := C ∩ T ⁻¹' B
  have hd : MeasurableSet D := hc.inter (ht.measurable hb)
  let S := T '' (A ∩ D)
  have hs : MeasurableSet S :=
    (ha.inter hd).image_of_measurable_injOn ht.measurable (hi.mono inter_subset_left)
  have hS : S ⊆ B := by rintro _ ⟨x,hx,rfl⟩; exact hx.2.2
  have h1 := h S hs hS
  rw [Measure.map_apply ht.measurable hs, Measure.map_apply ht.measurable hs,
    Measure.restrict_apply (ht.measurable hs), Measure.restrict_apply (ht.measurable hs)] at h1
  have h2 : μ.real (A ∩ D) ≤ μ.real (T ⁻¹' S ∩ Cᶜ) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact le_trans (measure_mono (show A ∩ D ⊆ T ⁻¹' S ∩ C from fun x hx => ⟨mem_image_of_mem _ hx, hx.2.1⟩)) h1
  have h3 : 2 * μ.real (A ∩ D) ≤ μ.real S := by
    have h4 := measureReal_mono (μ := μ)
      (show A ∩ D ⊆ T ⁻¹' S ∩ C from fun x hx => ⟨mem_image_of_mem _ hx,hx.2.1⟩)
    rw [← ht.measureReal_preimage hs.nullMeasurableSet]
    have h5 := measureReal_inter_add_sdiff (μ := μ) (s := T ⁻¹' S) hc
    rw [Set.sdiff_eq] at h5
    linarith
  have hdiff : MeasurableSet (T '' (A \ D)) :=
    (ha.diff hd).image_of_measurable_injOn ht.measurable (hi.mono sdiff_subset)
  have h4 : μ.real (A \ D) ≤ μ.real (T '' (A \ D)) := by
    rw [← ht.measureReal_preimage hdiff.nullMeasurableSet]
    exact measureReal_mono (subset_preimage_image _ _)
  have hdis : Disjoint S (T '' (A \ D)) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy.2 (hi hy.1 hx.1 he |>.symm ▸ hx.2)
  have hh := measureReal_union (μ := μ) hdis hdiff
  rw [show S ∪ T '' (A \ D) = T '' A by
    unfold S; rw [← image_union, inter_union_sdiff]] at hh
  change μ.real A + μ.real (A ∩ D) ≤ _
  linarith [measureReal_inter_add_sdiff (μ := μ) (s := A) hd]

theorem predict_or_expand (ht : MeasurePreserving T μ μ) {C : Set X} (hc : MeasurableSet C) :
    (∃ B, MeasurableSet B ∧ C =ᵐ[μ] T ⁻¹' B) ∨
    ∃ D, MeasurableSet D ∧ μ D ≠ 0 ∧ ∀ A, MeasurableSet A → InjOn T A →
      μ.real A + μ.real (A ∩ D) ≤ μ.real (T '' A) := by
  obtain ⟨B,hb,hl,hr⟩ := hahn_decomposition ((μ.restrict C).map T) ((μ.restrict Cᶜ).map T)
  by_cases h : μ (C ∩ T ⁻¹' Bᶜ) = 0
  · by_cases h' : μ (Cᶜ ∩ T ⁻¹' B) = 0
    · left
      refine ⟨B,hb,ae_eq_set.mpr ?_⟩
      rw [Set.sdiff_eq, Set.sdiff_eq, inter_comm (T ⁻¹' B)]
      exact ⟨h,h'⟩
    · right
      refine ⟨_, hc.compl.inter (ht.measurable hb), h', branch_gain ht hb hc.compl ?_⟩
      simpa only [compl_compl] using hl
  · exact Or.inr ⟨_,hc.inter (ht.measurable hb.compl),h,branch_gain ht hb.compl hc hr⟩
end SignedPowerCriterionEquidistributionPositiveEntropy
