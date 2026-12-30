/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.OrbitError
public import SignedPowerCriterionEquidistributionPositiveEntropy.OrbitDraw

/-!
# Approximating the character integral

Invariance allows each row to be read at any available offset.
A finite sum over cylinders then approximates the same integral
at all offsets used by the resampling estimate.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset
variable {p : ℕ} [hp : Fact p.Prime] {μ : ProbabilityMeasure UnitAddCircle}

private theorem cylinder_approx (μ : ProbabilityMeasure UnitAddCircle)
    {N : ℕ} (g : Fin (p^N) → ℂ) (f : UnitAddCircle → ℂ) (hf : Continuous f)
    {δ : ℝ} (hd : ∀ z, dist (f z) (g (cylinderIndex p N z)) ≤ δ) :
    dist (∫ z, f z ∂μ.toMeasure)
      (∑ i, (μ.toMeasure.real (cylinderIndex p N ⁻¹' {i}) : ℂ) * g i) ≤ δ := by
  let u (i : Fin (p^N)) := (cylinderIndex p N ⁻¹' {i}).indicator (fun _ => g i)
  have hi (i) : Integrable (u i) μ.toMeasure :=
    (integrable_const _).indicator (cylinder_fiber N i)
  have he (z) : ∑ i, u i z = g (cylinderIndex p N z) := by simp [u,Set.indicator]
  have hs : (∫ z, ∑ i, u i z ∂μ.toMeasure) =
      ∑ i, (μ.toMeasure.real (cylinderIndex p N ⁻¹' {i}) : ℂ) * g i := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine sum_congr rfl fun i _ => ?_
    unfold u
    rw [integral_indicator (cylinder_fiber N i), setIntegral_const,Complex.real_smul]
  rw [← hs, dist_eq_norm, ← integral_sub
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_finsetSum _ fun i _ => hi i)]
  refine (norm_integral_le_of_norm_le_const (C := δ) (Eventually.of_forall fun z => ?_)).trans
    (by rw [probReal_univ, mul_one])
  rw [he,← dist_eq_norm]
  exact hd z

theorem orbit_integral (hm : MeasurePreserving (timesMap p) μ.toMeasure μ.toMeasure)
    (h : ℤ) {r v m q N : ℕ} (hv : m ≤ p^v) (hN : v+q ≤ N)
    (e : Fin r → ℕ) (he : ∀ b, e b ≤ v) (a : Fin r → PadicInt p)
    (ha : (m : PadicInt p) = ∑ i, (p : PadicInt p)^(e i) * a i)
    {δ : ℝ} (hd : ∀ z z' : UnitAddCircle, dist z z' ≤ ((r : ℝ)+2)/(p : ℝ)^q →
      dist (fourier h z) (fourier h z') ≤ δ) :
    dist (∫ z, fourier (h * m) z ∂μ.toMeasure)
      (∑ i, (μ.toMeasure.real (cylinderIndex p N ⁻¹' {i}) : ℂ) *
        ∏ b, fourier h (ZMod.toAddCircle (window (v-e b) q (a b * (i.val : PadicInt p))))) ≤ δ := by
  let n := N - (v+q)
  have heq : (∫ z, fourier (h * m) z ∂μ.toMeasure) =
      ∫ z, fourier h (timesMap m ((timesMap p)^[n] z)) ∂μ.toMeasure := by
    have heq' : (∫ z, fourier (h * m) z ∂μ.toMeasure) =
        ∫ z, fourier (h * m) ((timesMap p)^[n] z) ∂μ.toMeasure := by
      rw [← integral_map (hm.iterate n).measurable.aemeasurable
        (fourier (h * m)).continuous.aestronglyMeasurable, (hm.iterate n).map_eq]
    rw [heq']
    simp only [fourier_apply, timesMap, mul_smul, natCast_zsmul]
  rw [heq]
  refine cylinder_approx μ _ _ ((fourier h).continuous.comp
    ((show Continuous (timesMap m) from continuous_nsmul m).comp
      ((show Continuous (timesMap p) from continuous_nsmul p).iterate n))) ?_
  intro z
  have h' := hd _ _ (orbit_error hv e he a ha n z)
  have hu (y : Fin r → UnitAddCircle) : fourier h (∑ b, y b) = ∏ b, fourier h (y b) := by
    simpa [fourier_apply] using fourier_translate_sum h 0 y
  rw [hu, show n+(v+q) = N from Nat.sub_add_cancel hN] at h'
  exact h'

end SignedPowerCriterionEquidistributionPositiveEntropy
