/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Arc

/-!
# A continuous minorant for grid data

For a finite array of cell costs bounded below by m, the minorant keeps
that lower bound everywhere and loses at most a fraction δ of the mean
excess above m. Left endpoints belong to the cell on their right.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset
open Set (Ico Ioo)

theorem grid_minorant {n : ℕ} [NeZero n] (V : ZMod n → ℝ) {m U : ℝ}
    (hm : ∀ i, m ≤ V i) (hU : ∑ i, V i = n * U) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ f : C(UnitAddCircle, ℝ), (∀ z, m ≤ f z) ∧
      (∀ i : ZMod n, ∀ t ∈ Ico ((i.val : ℝ) / n) ((i.val + 1 : ℝ) / n), f t ≤ V i) ∧
      m + (1 - δ) * (U-m) ≤ ∫ z, f z ∂circleLebesgue.toMeasure := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hb (i : ZMod n) : (i.val + 1 : ℝ) / n ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast i.val_lt
  choose ψ hψ hz hi using fun i : ZMod n =>
    arc_bump (show 0 ≤ (i.val : ℝ) / n by positivity) (hb i)
      ((div_lt_div_iff_of_pos_right hn).mpr (by linarith)) hδ hδ'
  let g := fun (i : ZMod n) (z : UnitAddCircle) => (V i - m) * ψ i z
  have hc (i) : Continuous (g i) := continuous_const.mul (ψ i).continuous
  let f : C(UnitAddCircle, ℝ) := ⟨fun z => m + ∑ i, g i z,
    continuous_const.add (continuous_finsetSum _ (fun i _ => hc i))⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z
    exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hm i)) (hψ i z).1)
  · intro i t ht
    have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨(by positivity : 0 ≤ (i.val : ℝ)/n).trans ht.1,
      ht.2.trans_le (hb i)⟩
    change m + ∑ j, g j t ≤ V i
    rw [sum_eq_single i]
    · unfold g
      linarith [mul_le_of_le_one_right (sub_nonneg.mpr (hm i)) (hψ i t).2]
    · intro j _ hj
      have hn' : t ∉ Ioo ((j.val : ℝ)/n) ((j.val+1 : ℝ)/n) := by
        intro h
        have h₁ := (div_lt_div_iff_of_pos_right hn).mp (ht.1.trans_lt h.2)
        have h₂ := (div_lt_div_iff_of_pos_right hn).mp (h.1.trans ht.2)
        apply hj
        apply ZMod.val_injective
        have h₃ : i.val < j.val + 1 := by exact_mod_cast h₁
        have h₄ : j.val < i.val + 1 := by exact_mod_cast h₂
        omega
      simp [g, hz j t ht' hn']
    · simp
  · have hg (i) : Integrable (g i) circleLebesgue.toMeasure :=
      (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change _ ≤ ∫ z, m + ∑ i, g i z ∂circleLebesgue.toMeasure
    rw [integral_add (integrable_const m) (integrable_finsetSum _ (fun i _ => hg i)),
      integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun i _ => hg i)]
    apply add_le_add_right
    calc
      _ = ∑ i, (V i - m) * ((1-δ) * (1 / n)) := by
        rw [← sum_mul, sum_sub_distrib, hU, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        field_simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        unfold g
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hm i))
        simpa only [← sub_div, add_sub_cancel_left] using hi i

end SignedPowerCriterionEquidistributionPositiveEntropy
