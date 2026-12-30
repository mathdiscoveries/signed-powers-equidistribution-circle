/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Draw

/-!
# Finite character tests

A finite set of frequencies and one tolerance suffice for any fixed
trigonometric polynomial. This applies both to the normalized discrepancy
of row averages and to the error in a single conditional expectation.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset Submodule
open scoped Real

theorem finite_test (g : C(UnitAddCircle, ℂ)) (hg : g ∈ span ℂ (Set.range (@fourier (1 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℤ) (η : ℝ), 0 < η ∧
      ∀ (B : ℝ), 0 ≤ B → ∀ T : C(UnitAddCircle, ℂ) →ₗ[ℂ] ℂ,
        (∀ h ∈ S, ‖T (fourier h)‖ ≤ η * B) → ‖T g‖ ≤ ε * B := by
  induction hg using Submodule.span_induction generalizing ε with
  | mem g hg =>
    obtain ⟨h,rfl⟩ := hg
    exact ⟨{h}, ε, hε, fun _ _ _ H => H h (mem_singleton_self _)⟩
  | zero =>
    exact ⟨∅, ε, hε, fun _ hb _ _ => by rw [map_zero, norm_zero]; exact mul_nonneg hε.le hb⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨S,η,hη,hf⟩ := ihf (half_pos hε)
    obtain ⟨D,θ,hθ,hg⟩ := ihg (half_pos hε)
    refine ⟨S ∪ D, min η θ, lt_min hη hθ, ?_⟩
    intro B hB T hT
    rw [map_add]
    have h₁ := hf B hB T (fun h hh => (hT h (mem_union_left _ hh)).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hB))
    have h₂ := hg B hB T (fun h hh => (hT h (mem_union_right _ hh)).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hB))
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  | smul c f _ ih =>
    obtain ⟨S,η,hη,hf⟩ := ih (show 0 < ε / (‖c‖ + 1) by positivity)
    refine ⟨S, η, hη, ?_⟩
    intro B hB T hT
    rw [map_smul, smul_eq_mul, norm_mul]
    calc
      _ ≤ (‖c‖ + 1) * (ε / (‖c‖ + 1) * B) :=
        mul_le_mul (by linarith) (hf B hB T hT) (norm_nonneg _) (by positivity)
      _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {r : ℕ}

theorem draw_close (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (A : Fin r → ℕ) (k : ℕ) {L v : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε : ε ≤ 1) (hv : Real.logb p 2 + v ≤ ε*L/2)
    (a : Fin r → PadicInt p) (ha : ∀ b, IsUnit (a b)) (c : UnitAddCircle) (i : Ω)
    (g : C(UnitAddCircle, ℂ)) (S : Finset ℤ) (η δ : ℝ)
    (hS : ∀ h ∈ S, padicValNat p (Int.natAbs h) ≤ v)
    (hη : Real.exp (-(ε / 2 / 2 * (1 - Real.cos (2 * π / ((p : ℝ)^L)))) *
        ∑ b, goodChance w x ε k L (A b) i) ≤ η)
    (ht : ∀ T : C(UnitAddCircle, ℂ) →ₗ[ℂ] ℂ,
      (∀ h ∈ S, ‖T (fourier h)‖ ≤ η * 1) → ‖T g‖ ≤ δ * 1) :
    ‖draw w x A (k+L) a c i g - ∫ z, g z ∂circleLebesgue.toMeasure‖ ≤ δ := by
  have hi (f : C(UnitAddCircle, ℂ)) : Integrable f circleLebesgue.toMeasure :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T : C(UnitAddCircle, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => draw w x A (k+L) a c i f - ∫ z, f z ∂circleLebesgue.toMeasure
    map_add' := by
      intro f g
      simp only [draw_add, ContinuousMap.add_apply, integral_add (hi f) (hi g)]
      ring
    map_smul' := by
      intro b f
      simp only [draw_smul, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul, RingHom.id_apply]
      ring }
  refine (ht T ?_).trans_eq (mul_one _)
  intro h hh
  change ‖draw _ _ _ _ _ _ _ _ - ∫ z, fourier h z ∂circleLebesgue.toMeasure‖ ≤ _
  rw [mul_one]
  by_cases hz : h = 0
  · simp [hz, draw_zero_frequency hs]
    exact (Real.exp_pos _).le.trans hη
  have hzero : (∫ z, fourier h z ∂circleLebesgue.toMeasure) = 0 :=
    integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hz zero_lt_one)
  rw [hzero, sub_zero]
  exact (draw_contraction hw hs x A k hL hε hv h hz (hS h hh) a ha c i).trans hη

end SignedPowerCriterionEquidistributionPositiveEntropy
