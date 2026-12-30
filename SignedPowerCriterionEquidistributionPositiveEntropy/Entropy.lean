/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Bernoulli
public import SignedPowerCriterionEquidistributionPositiveEntropy.Coding

/-!
# Positive entropy of coded binary sequences

The maximum probability of a digit controls the entropy of every finite
block from below. The binary partition on the circle reads such blocks
almost surely under the coded product law.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


local notation "Ω" => ℕ → Fin 2
local notation "shift" => fun x : Ω => fun i : ℕ => x (i+1)
local notation "𝕋" => AddCircle (1 : ℝ)
variable {p : ℕ} [hp : Fact p.Prime]

private theorem entropy_lower (μ : ProbabilityMeasure 𝕋) (f : 𝕋 → Fin 2)
    (hf : Measurable f) {a : ℝ} (ha : 0 < a) (hlt : a < 1)
    (hb : ∀ n : ℕ, ∀ w : Fin n → Fin 2, μ.toMeasure.real
      {z | (fun i : Fin n => f ((timesMap p)^[i.val] z)) = w} ≤ a ^ n) :
    0 < entropyBase p (timesMap p) μ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpos : 0 < ENNReal.ofReal (-Real.logb p a) :=
    ENNReal.ofReal_pos.mpr (neg_pos.mpr (Real.logb_neg hp1 ha hlt))
  unfold entropyBase
  refine lt_of_lt_of_le hpos (le_iSup_of_le 2 (le_iSup_of_le f
    (le_iSup_of_le hf (le_iInf fun n => ENNReal.ofReal_le_ofReal ?_))))
  let block (z : 𝕋) : Fin (n+1) → Fin 2 := fun i => f ((timesMap p)^[i.val] z)
  have hm : Measurable block :=
    measurable_pi_iff.2 fun i => hf.comp
      ((show Measurable (timesMap p) from (continuous_nsmul p).measurable).iterate _)
  let mass (w : Fin (n+1) → Fin 2) := μ.toMeasure.real (block ⁻¹' {w})
  have hsum : ∑ w, mass w = 1 := by
    unfold mass
    rw [sum_measureReal_preimage_singleton _ (fun w _ => hm (measurableSet_singleton w))]
    simp
  apply (le_div_iff₀ (by positivity : (0:ℝ) < n + 1)).2
  calc
    _ = ∑ w, -(mass w * Real.logb p (a ^ (n+1))) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, Real.logb_pow]
      push_cast
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w _
      change -(mass w * _) ≤ -(mass w * Real.logb p (mass w))
      rcases (show 0 ≤ mass w from measureReal_nonneg).eq_or_lt with h|h
      · rw [← h, zero_mul, zero_mul]
      · exact neg_le_neg (mul_le_mul_of_nonneg_left
          (Real.logb_le_logb_of_le hp1 h (hb _ w)) h.le)

variable (ν : Measure (Fin 2)) [IsProbabilityMeasure ν]
local notation "ℙᵦ" => Measure.infinitePi (fun _ : ℕ => ν)

theorem coded_entropy (μ : ProbabilityMeasure 𝕋)
    (hμ : μ.toMeasure = (ℙᵦ).map (fun x => (radix p x : 𝕋)))
    {a : ℝ} (ha : 0 < a) (hlt : a < 1) (hb : ∀ b, ν.real {b} ≤ a) :
    0 < entropyBase p (timesMap p) μ := by
  apply entropy_lower μ (readBit p) (readBit_measurable p) ha hlt
  intro n w
  let block (z : 𝕋) : Fin n → Fin 2 := fun i => readBit p ((timesMap p)^[i.val] z)
  have hm : Measurable block :=
    measurable_pi_iff.2 fun i => (readBit_measurable _).comp
      ((show Measurable (timesMap p) from (continuous_nsmul p).measurable).iterate _)
  change μ.toMeasure.real (block ⁻¹' {w}) ≤ _
  rw [hμ, measureReal_def, Measure.map_apply radix_map (hm (measurableSet_singleton w))]
  refine le_trans (le_of_eq (congrArg ENNReal.toReal (measure_congr ?_))) (prefix_bound ν hb w)
  have hzero : ∀ᵐ x ∂ℙᵦ, ∀ i : ℕ, ∃ j, (shift) ((shift)^[i] x) j = 0 := by
    apply ae_all_iff.2
    intro i
    simpa only [Function.iterate_succ_apply'] using ((binary_shift_ergodic ν).toMeasurePreserving.iterate (i+1)).quasiMeasurePreserving.ae
      (ae_has_zero ν hb hlt)
  filter_upwards [hzero] with x hx
  have heq : block (radix p x) = fun i : Fin n => x i.val := by
    funext i
    unfold block
    rw [← (radix_semiconj (p := p)).iterate_right i.val x, readBit_radix (hx i.val)]
    have hi (k : ℕ) : ∀ j, ((shift)^[k] x) j = x (j+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro j
        rw [Function.iterate_succ_apply']
        exact (ih (j+1)).trans (congrArg x (by omega))
    simpa using hi i.val 0
  change (block (radix p x) = w) = ((fun i : Fin n => x i.val) = w)
  rw [heq]

end SignedPowerCriterionEquidistributionPositiveEntropy
