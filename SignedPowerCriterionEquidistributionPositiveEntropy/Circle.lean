/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Signed
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Bounded signed weights and the Fourier obstruction

The first character controls every signed power for invariant laws. Weak convergence
to Haar forces the character integral to approach zero at each fixed positive frequency.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


local notation "𝕋" => AddCircle (1 : ℝ)

variable {p : ℕ} {μ : ProbabilityMeasure 𝕋}

private theorem iterate_times (p e : ℕ) (x : 𝕋) :
    (timesMap p)^[e] x = (p ^ e) • x := by
  induction e with
  | zero => simp
  | succ e ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]; rfl

private theorem summand_norm (p e : ℕ) (b : Bool) (x : 𝕋) :
    ‖fourier (summand p e b) x - 1‖ =
      ‖fourier 1 ((timesMap p)^[e] x) - 1‖ := by
  rw [iterate_times, fourier_one]
  have hx : fourier ((p : ℤ) ^ e) x = (AddCircle.toCircle ((p ^ e) • x) : ℂ) := by
    rw [fourier_apply, ← Nat.cast_pow, natCast_zsmul]
  cases b
  · exact congrArg (fun z => ‖z - 1‖) hx
  · change ‖fourier (-((p : ℤ) ^ e)) x - 1‖ = _
    rw [fourier_neg, hx, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
    simp

private theorem sum_norm {ι : Type} (s : Finset ι) (z : ι → ℤ) (x : 𝕋) :
    ‖fourier (∑ i ∈ s, z i) x - 1‖ ≤ ∑ i ∈ s, ‖fourier (z i) x - 1‖ := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, fourier_zero, sub_self, norm_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, fourier_add]
    let a := fourier (z i) x
    let b := fourier (∑ j ∈ s, z j) x
    change ‖a * b - 1‖ ≤ _
    rw [show a * b - 1 = (a - 1) * b + (b - 1) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul, show ‖b‖ = 1 from Circle.norm_coe _, mul_one]

/-- Fourier estimate in the converse direction of Section 4. -/
theorem signed_fourier (hμ : MeasurePreserving (timesMap p) μ.toMeasure μ.toMeasure)
    (z : ℤ) : ‖(∫ x, fourier z x ∂μ.toMeasure) - 1‖ ≤
      (signedPowerWeight p z : ℝ) * ∫ x, ‖fourier 1 x - 1‖ ∂μ.toMeasure := by
  obtain ⟨e, b, he⟩ := signed_exists p z
  let g : 𝕋 → ℝ := fun x => ‖fourier 1 x - 1‖
  have hc (n : ℤ) : Continuous (fun x : 𝕋 => fourier n x - 1) :=
    (fourier n).continuous.sub continuous_const
  have hg : Continuous g := (hc 1).norm
  have hi (i : Fin (signedPowerWeight p z)) :
      Integrable (fun x => g ((timesMap p)^[e i] x)) μ.toMeasure :=
    (hg.comp ((show Continuous (timesMap p) from continuous_nsmul p).iterate _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq (n : ℕ) :
      (∫ x, g ((timesMap p)^[n] x) ∂μ.toMeasure) = ∫ x, g x ∂μ.toMeasure := by
    rw [← integral_map (hμ.iterate n).measurable.aemeasurable hg.aestronglyMeasurable,
      (hμ.iterate n).map_eq]
  have hone : (∫ _ : 𝕋, (1 : ℂ) ∂μ.toMeasure) = 1 := by simp
  conv_lhs => rhs; rw [← hone]
  rw [← integral_sub ((fourier z).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, ∑ i, g ((timesMap p)^[e i] x) ∂μ.toMeasure := by
      apply integral_mono ((hc z).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_finsetSum _ fun i _ => hi i)
      intro x
      have ht := sum_norm Finset.univ (fun i => summand p (e i) (b i)) x
      simp only [he, summand_norm] at ht
      exact ht
    _ = _ := by
      rw [integral_finsetSum _ fun i _ => hi i]
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl

theorem weak_fourier {M : Set ℕ}
    (ht : Tendsto (fun m => timesPushforward m μ) (atTop ⊓ 𝓟 M) (𝓝 circleLebesgue))
    {D : ℕ} (hD : 0 < D) :
    Tendsto (fun m : ℕ => ∫ x, fourier (↑(D * m) : ℤ) x ∂μ.toMeasure)
      (atTop ⊓ 𝓟 M) (𝓝 0) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
    (BoundedContinuousFunction.mkOfCompact (fourier (D : ℤ)))
  change Tendsto (fun m => ∫ x, fourier (D : ℤ) x ∂(timesPushforward m μ).toMeasure)
    _ (𝓝 (∫ x, fourier (D : ℤ) x ∂circleLebesgue.toMeasure)) at h
  have hz : (∫ x, fourier (D : ℤ) x ∂circleLebesgue.toMeasure) = 0 :=
    integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index (by exact_mod_cast hD.ne') zero_lt_one)
  rw [hz] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  unfold timesPushforward
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (show Continuous (timesMap m) from continuous_nsmul m).aemeasurable
    (fourier (D : ℤ)).continuous.aestronglyMeasurable]
  simp only [fourier_apply, timesMap, natCast_zsmul, mul_smul]

/-- A single concentrated invariant law rules out an infinite exceptional set
at its corresponding signed weight threshold. -/
theorem finite_of_convergence {M : Set ℕ} {D R : ℕ} (hD : 0 < D)
    (hμ : MeasurePreserving (timesMap p) μ.toMeasure μ.toMeasure)
    (hsmall : (R : ℝ) * (∫ x, ‖fourier 1 x - 1‖ ∂μ.toMeasure) < 1)
    (ht : Tendsto (fun m => timesPushforward m μ) (atTop ⊓ 𝓟 M) (𝓝 circleLebesgue)) :
    {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite := by
  have hlim := ((weak_fourier ht hD).sub_const 1).norm
  simp only [zero_sub, norm_neg, norm_one] at hlim
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_inf_principal.1
    (hlim.eventually (lt_mem_nhds hsmall)))
  apply (Set.finite_Iio N).subset
  intro m hm
  change m < N
  apply lt_of_not_ge
  intro h
  exact (not_le_of_gt (hN m h hm.1)) ((signed_fourier hμ _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.2) (integral_nonneg fun _ => norm_nonneg _)))

end SignedPowerCriterionEquidistributionPositiveEntropy
