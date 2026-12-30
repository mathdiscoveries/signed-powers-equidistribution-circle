/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Divergence
public import SignedPowerCriterionEquidistributionPositiveEntropy.Character

/-!
# Entropy forces dispersion of final blocks

Compare the block law with an equal mixture of the uniform law and
the uniform law on a small set. This bounds the mass that any phase
fiber can have at a high-entropy prefix.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {p L v : ℕ} [hp : Fact p.Prime]

theorem entropy_small_set (w : ZMod (p^L) → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (S : Finset (ZMod (p^L))) (hne : S.Nonempty) (hc : S.card ≤ p^v) :
    -(∑ i, w i * Real.logb p (w i)) ≤
      Real.logb p 2 + v + (1 - ∑ i ∈ S, w i) * L := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  let b := fun i : ZMod (p^L) =>
    ((if i ∈ S then (S.card : ℝ)⁻¹ else 0) + ((p : ℝ)^L)⁻¹) / 2
  have hb (i) : 0 < b i := by unfold b; split <;> positivity
  have hsum : ∑ i, b i = 1 := by
    unfold b
    rw [← sum_div, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, sum_const, card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel₀ hpos.ne', mul_inv_cancel₀ (by positivity)]
    norm_num
  have hd := divergence_nonneg hp' w b hw (fun i => (hb i).le) hs hsum (fun i _ => hb i)
  have he (i) : w i * Real.logb p (w i / b i) ≤ w i * Real.logb p (w i) +
      w i * (Real.logb p 2 + v + L) - (if i ∈ S then w i * L else 0) := by
    by_cases hi : w i = 0
    · simp [hi]
    rw [Real.logb_div hi (hb i).ne']
    have aux (a : ℕ) (h : ((p : ℝ)^a)⁻¹/2 ≤ b i) :
        -Real.logb p (b i) ≤ Real.logb p 2 + a := by
      have h' := Real.logb_le_logb_of_le hp' (by positivity) h
      rw [Real.logb_div (by positivity) (by norm_num), Real.logb_inv, Real.logb_pow,
        Real.logb_self_eq_one hp'] at h'
      linarith
    split
    · next hm =>
      have hv := aux v (by
        unfold b
        rw [ite_eq_left hm]
        have hu : ((p : ℝ)^v)⁻¹ ≤ (S.card : ℝ)⁻¹ :=
          (inv_anti₀ hpos (by exact_mod_cast hc))
        exact div_le_div_of_nonneg_right (hu.trans (le_add_of_nonneg_right (by positivity)))
          (by norm_num))
      linarith only [mul_le_mul_of_nonneg_left hv (hw i)]
    · next hm =>
      have hl := aux L (by simp [b, hm])
      linarith only [mul_le_mul_of_nonneg_left hl (hw i), mul_nonneg (hw i) (Nat.cast_nonneg (α := ℝ) v)]
  have h := hd.trans (sum_le_sum (s := univ) (fun i _ => he i))
  rw [sum_sub_distrib, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    ← sum_mul, ← sum_mul, hs] at h
  linarith

theorem spread_of_entropy (hL : 0 < L) {ε : ℝ} (hε : ε ≤ 1)
    (hv : Real.logb p 2 + v ≤ ε*L/2)
    (w : ZMod (p^L) → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (he : ε*L ≤ -(∑ i, w i * Real.logb p (w i))) :
    ∀ S : Finset (ZMod (p^L)), S.card ≤ p^v → ∑ i ∈ S, w i ≤ 1 - ε/2 := by
  intro S hc
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h, sum_empty]
    linarith
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hL : (0 : ℝ) < L)
  linarith [entropy_small_set w hw hs S h hc]

end SignedPowerCriterionEquidistributionPositiveEntropy
