/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Decoder

/-!
# Haar probability under permutations of prefixes

A map preserving and reflecting every residue equivalence permutes the
finite quotient at each level. The cylinders form a generating π-system,
so the map preserves normalized Haar measure.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Metric TopologicalSpace

variable {p : ℕ} [hp : Fact p.Prime]

private theorem residue_basis :
    IsTopologicalBasis {s : Set (PadicInt p) | ∃ n : ℕ, ∃ x : PadicInt p,
      s = {y | PadicInt.toZModPow n y = PadicInt.toZModPow n x}} := by
  have hball (x : PadicInt p) (n : ℕ) :
      ball x ((p : ℝ)^(-(n : ℤ))) ⊆ {y | PadicInt.toZModPow n y = PadicInt.toZModPow n x} :=
    fun y hy => (congr_norm y x _).mpr (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le)
  have hp0 := hp.out.pos
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨n, x, rfl⟩
    apply Metric.isOpen_iff.mpr
    intro y hy
    exact ⟨_, by positivity, fun z hz => (hball y n hz : PadicInt.toZModPow n z =
      PadicInt.toZModPow n y).trans hy⟩
  · intro x U hx hU
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨_, ⟨n, x, rfl⟩, rfl, fun y hy => hsub ?_⟩
    rw [mem_ball, dist_eq_norm]
    exact ((congr_norm y x _).mp hy).trans_lt hn

private theorem residue_pi :
    IsPiSystem {s : Set (PadicInt p) | ∃ n : ℕ, ∃ x : PadicInt p,
      s = {y | PadicInt.toZModPow n y = PadicInt.toZModPow n x}} := by
  rintro _ ⟨n, x, rfl⟩ _ ⟨m, y, rfl⟩ ⟨z, hzx, hzy⟩
  refine ⟨max n m, z, ?_⟩
  change PadicInt.toZModPow n z = PadicInt.toZModPow n x at hzx
  change PadicInt.toZModPow m z = PadicInt.toZModPow m y at hzy
  ext u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← hzx, ← hzy]
  have hsub (i j : ℕ) (hij : i ≤ j) (h : PadicInt.toZModPow j u = PadicInt.toZModPow j z) :
      PadicInt.toZModPow i u = PadicInt.toZModPow i z := by
    rw [← PadicInt.cast_toZModPow _ _ hij u, ← PadicInt.cast_toZModPow _ _ hij z, h]
  constructor
  · intro h
    rcases le_total n m with hn | hm
    · rw [max_eq_right hn]; exact h.2
    · rw [max_eq_left hm]; exact h.1
  · exact fun h => ⟨hsub _ _ (le_max_left _ _) h, hsub _ _ (le_max_right _ _) h⟩

variable [MeasurableSpace (PadicInt p)] [BorelSpace (PadicInt p)]

theorem preserves_residues (μ : Measure (PadicInt p)) [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] (g : PadicInt p → PadicInt p)
    (hg : ∀ n x y, PadicInt.toZModPow n (g x) = PadicInt.toZModPow n (g y) ↔
      PadicInt.toZModPow n x = PadicInt.toZModPow n y) : MeasurePreserving g μ μ := by
  have hc : Continuous g := by
    apply Metric.continuous_iff.mpr
    intro x ε hε
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    have hp0 := hp.out.pos
    refine ⟨(p : ℝ)^(-(n : ℤ)), by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    exact ((congr_norm _ _ _).mp ((hg n y x).mpr ((congr_norm _ _ _).mpr hy.le))).trans_lt hn
  refine ⟨hc.measurable, ?_⟩
  have : IsProbabilityMeasure (μ.map g) :=
    ⟨by rw [Measure.map_apply hc.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans residue_basis.borel_eq_generateFrom)
    residue_pi ?_ (by simp)
  rintro _ ⟨n, x, rfl⟩
  let f (a : ZMod (p^n)) := PadicInt.toZModPow n (g a.val)
  have hi : Function.Injective f := by
    intro a b hab
    simpa using (hg n _ _).mp hab
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hi (PadicInt.toZModPow n x)
  have hm : MeasurableSet {y : PadicInt p | PadicInt.toZModPow n y = PadicInt.toZModPow n x} :=
    (residue_basis.isOpen ⟨n, x, rfl⟩).measurableSet
  have he : g ⁻¹' {y : PadicInt p | PadicInt.toZModPow n y = PadicInt.toZModPow n x} =
      {y : PadicInt p | PadicInt.toZModPow n y = a} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← ha, f, hg, map_natCast, ZMod.natCast_zmod_val]
  rw [Measure.map_apply hc.measurable hm, he, residue_mass, residue_mass]

end SignedPowerCriterionEquidistributionPositiveEntropy
