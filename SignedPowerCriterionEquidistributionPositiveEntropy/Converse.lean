/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Entropy
public import SignedPowerCriterionEquidistributionPositiveEntropy.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Necessity of the signed-power condition

Choosing a sufficiently small Bernoulli parameter gives an ergodic positive-entropy
law concentrated near zero. Convergence for this law tests one weight threshold
at all positive integral frequencies.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open ProbabilityTheory
local notation "Ω" => ℕ → Fin 2
local notation "shift" => fun x : Ω => fun i : ℕ => x (i+1)
local notation "𝕋" => AddCircle (1 : ℝ)

variable {p : ℕ} [hp : Fact p.Prime]

private theorem radix_integrable (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] :
    Integrable (radix p) (Measure.infinitePi (fun _ : ℕ => ν)) := by
  apply Integrable.of_bound radix_measurable.aestronglyMeasurable 1
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (radix_nonneg _ _)]; exact radix_le _

private theorem radix_mean (t : unitInterval) :
    let ν := bernoulliMeasure (1 : Fin 2) 0 t
    (∫ x, radix p x ∂Measure.infinitePi (fun _ : ℕ => ν)) = (t : ℝ) / (p - 1 : ℝ) := by
  intro ν
  let ρ := Measure.infinitePi (fun _ : ℕ => ν)
  let b : Fin 2 → ℝ := fun i => i.val
  have hb : Measurable b := measurable_of_finite _
  have h0 : (∫ x : Ω, b (x 0) ∂ρ) = (t : ℝ) := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hb.aestronglyMeasurable]
    unfold ρ
    rw [Measure.infinitePi_map_eval]
    simp [ν, integral_bernoulliMeasure, b]
  have hm := (binary_shift_ergodic ν).toMeasurePreserving
  have hs : (∫ x, radix p ((shift) x) ∂ρ) = ∫ x, radix p x ∂ρ := by
    rw [← integral_map hm.measurable.aemeasurable radix_measurable.aestronglyMeasurable]
    exact congrArg (fun m => ∫ x, radix p x ∂m) hm.map_eq
  have hi : Integrable (fun x : Ω => b (x 0)) ρ := by
    apply Integrable.of_bound (hb.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
    refine ae_of_all _ fun x => ?_
    exact (show ∀ i : Fin 2, ‖b i‖ ≤ 1 by intro i; fin_cases i <;> norm_num [b]) _
  have h : (p : ℝ) * (∫ x, radix p x ∂ρ) = (t : ℝ) + ∫ x, radix p x ∂ρ := by
    have hj : Integrable (fun x => radix p ((shift) x)) ρ :=
      hm.integrable_comp_of_integrable (radix_integrable (p := p) ν)
    rw [← integral_const_mul, ← h0, ← hs, ← integral_add hi hj]
    exact integral_congr_ae (ae_of_all _ fun x => radix_step x)
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  apply (eq_div_iff (sub_pos.mpr hp1).ne').2
  change (∫ x, radix p x ∂ρ) * _ = _
  linarith

private theorem first_char_bound {x : ℝ} (hx : 0 ≤ x) :
    ‖fourier 1 (x : 𝕋) - 1‖ ≤ 2 * Real.pi * x := by
  rw [fourier_coe_apply]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  convert h using 4
  push_cast
  ring

theorem concentrated (R : ℕ) (p : ℕ) [hp' : Fact p.Prime] :
    ∃ μ : ProbabilityMeasure 𝕋, Ergodic (timesMap p) μ.toMeasure ∧
      0 < entropyBase p (timesMap p) μ ∧
      (R : ℝ) * (∫ x, ‖fourier 1 x - 1‖ ∂μ.toMeasure) < 1 := by
  obtain ⟨r, hr0, hr⟩ := exists_between (show (0 : ℝ) < min (1/2) (1 / (R * (2 * Real.pi) + 1)) by
    positivity)
  obtain ⟨hr2,hr1⟩ := lt_min_iff.mp hr
  let t : unitInterval := ⟨r, hr0.le, by linarith⟩
  let ν := bernoulliMeasure (1 : Fin 2) 0 t
  let ρ := Measure.infinitePi (fun _ : ℕ => ν)
  let μ : ProbabilityMeasure 𝕋 := ⟨ρ.map (fun x => (radix p x : 𝕋)),
    (Measure.isProbabilityMeasure_map_iff radix_map.aemeasurable).mpr inferInstance⟩
  have hm : MeasurePreserving (fun x => (radix p x : 𝕋)) ρ μ.toMeasure := ⟨radix_map, rfl⟩
  refine ⟨μ, hm.ergodic_of_ergodic_semiconj (binary_shift_ergodic ν)
    (continuous_nsmul p).measurable radix_semiconj, ?_, ?_⟩
  · apply coded_entropy ν μ rfl (a := 1-r) (by linarith) (by linarith)
    intro b
    fin_cases b
    · exact le_of_eq (bernoulliMeasure_real_apply_of_notMem_of_mem t
        (measurableSet_singleton _) (by decide) (by decide))
    · exact le_trans (le_of_eq (bernoulliMeasure_real_apply_of_mem_of_notMem t
        (measurableSet_singleton _) (by decide) (by decide))) (show r ≤ 1-r by linarith)
  · have hc : Continuous (fun x : 𝕋 => ‖fourier 1 x - 1‖) :=
      ((fourier 1).continuous.sub continuous_const).norm
    have hi := hc.integrable_of_hasCompactSupport (μ := μ.toMeasure) (HasCompactSupport.of_compactSpace _)
    have he : (∫ x, ‖fourier 1 x - 1‖ ∂μ.toMeasure) ≤ 2 * Real.pi * (r / (p - 1 : ℝ)) := by
      rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable]
      change _ ≤ 2 * Real.pi * ((t : ℝ) / (p - 1 : ℝ))
      rw [← radix_mean t, ← integral_const_mul]
      exact integral_mono (hm.integrable_comp_of_integrable hi)
        ((radix_integrable (p := p) ν).const_mul _) (fun x => first_char_bound (radix_nonneg _ _))
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.out.two_le
    have hrle : r / (p - 1 : ℝ) ≤ r := div_le_self hr0.le (by linarith)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (he.trans
      (mul_le_mul_of_nonneg_left hrle (by positivity))) (by positivity)) ?_
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < R * (2 * Real.pi) + 1)).mp hr1
    linarith

/-- The implication from convergence to signed-power escape, including
frequencies divisible by the prime. -/
theorem convergence_implies_escape {M : Set ℕ}
    (hB : ∀ μ : ProbabilityMeasure 𝕋, Ergodic (timesMap p) μ.toMeasure →
      0 < entropyBase p (timesMap p) μ →
      Tendsto (fun m => timesPushforward m μ) (atTop ⊓ 𝓟 M) (𝓝 circleLebesgue)) :
    ∀ D R : ℕ, 0 < D → 1 ≤ R → {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite := by
  intro D R hD _
  obtain ⟨μ,hμ,hent,hsmall⟩ := concentrated R p
  exact finite_of_convergence hD hμ.toMeasurePreserving hsmall (hB μ hμ hent)

end SignedPowerCriterionEquidistributionPositiveEntropy
