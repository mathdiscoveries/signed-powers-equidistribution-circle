/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Definitions
public import Mathlib.Tactic.Positivity

/-!
# Comparison of p-adic dimensions

At every level the occupied residues give a finite cover. Above the
upper box dimension, the sum of powers of the diameters is eventually
at most one. Countable stability of Hausdorff dimension then gives the
packing comparison.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open scoped NNReal
open Metric

variable {p : ℕ} [hp : Fact p.Prime]

private theorem base_gt : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

theorem boxBound (E : Set (PadicInt p)) :
    ∀ᶠ n : ℕ in atTop,
      Real.logb p ((PadicInt.toZModPow n '' E).ncard : ℝ) / n ≤ 1 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (div_le_one (by positivity)).mpr
  let S := PadicInt.toZModPow n '' E
  rcases Nat.eq_zero_or_pos S.ncard with h|h
  · change Real.logb p (S.ncard : ℝ) ≤ n
    simp [h]
  have hcard : S.ncard ≤ p ^ n := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using S.ncard_le_card
  calc
    _ ≤ Real.logb p ((p : ℝ) ^ n) :=
      Real.logb_le_logb_of_le base_gt (Nat.cast_pos.mpr h) (by exact_mod_cast hcard)
    _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one base_gt, mul_one]

theorem upperBoxDim_le_one (E : Set (PadicInt p)) : upperBoxDim E ≤ 1 := by
  unfold upperBoxDim
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) ?_) (boxBound E)
  intro n
  apply div_nonneg _ (by positivity)
  rcases Nat.eq_zero_or_pos (PadicInt.toZModPow n '' E).ncard with h|h
  · simp [h]
  exact Real.logb_nonneg base_gt (by exact_mod_cast h)

theorem packing_le_box (E : Set (PadicInt p)) : packingDim E ≤ upperBoxDim E := by
  unfold packingDim
  refine iInf_le_of_le (fun _ : ℕ => E) (iInf_le_of_le (Set.subset_iUnion (fun _ : ℕ => E) 0) ?_)
  simp

theorem packing_le_one (E : Set (PadicInt p)) : packingDim E ≤ 1 :=
  (packing_le_box E).trans (upperBoxDim_le_one E)

theorem packing_mono {E F : Set (PadicInt p)} (h : E ⊆ F) : packingDim E ≤ packingDim F := by
  unfold packingDim
  exact le_iInf fun V => le_iInf fun hV =>
    iInf_le_of_le V (iInf_le_of_le (h.trans hV) le_rfl)

theorem packing_singleton (x : PadicInt p) : packingDim {x} = 0 := by
  refine le_antisymm ((packing_le_box _).trans ?_) bot_le
  simp [upperBoxDim, limsup_const]

theorem packing_empty : packingDim (∅ : Set (PadicInt p)) = 0 := by
  exact le_antisymm ((packing_mono (Set.empty_subset {0})).trans
    (packing_singleton 0).le) bot_le

/-- The kernel description of reduction supplies the diameter estimate. -/
theorem fiber_diam (n : ℕ) (a : ZMod (p ^ n)) :
    ediam {x : PadicInt p | PadicInt.toZModPow n x = a} ≤
      ENNReal.ofReal ((p : ℝ)⁻¹ ^ n) := by
  apply ediam_le_of_forall_dist_le
  intro x hx y hy
  rw [dist_eq_norm, inv_pow, ← zpow_natCast, ← zpow_neg, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact Eq.trans hx (Eq.symm hy)

private theorem weight_bound {n k : ℕ} {a : ℝ} (hn : 0 < n)
    (h : Real.logb p (k : ℝ) / n < a) :
    (k : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ)⁻¹ ^ n) ^ a ≤ 1 := by
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans base_gt
  rcases Nat.eq_zero_or_pos k with hk|hk
  · simp [hk]
  have he := (Real.logb_lt_iff_lt_rpow base_gt (Nat.cast_pos.mpr hk)).mp
    ((div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mp h)
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_pow, Real.inv_rpow (by positivity), mul_inv_le_iff₀ (by positivity), one_mul,
    ← Real.rpow_natCast_mul (by positivity), mul_comm (n : ℝ)]
  exact he.le

theorem dimH_le_box (E : Set (PadicInt p)) : dimH E ≤ upperBoxDim E := by
  borelize (PadicInt p)
  apply dimH_le
  intro a ha
  by_contra! h
  unfold upperBoxDim at h
  have ht := ENNReal.toReal_strict_mono ENNReal.coe_ne_top h
  rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal'] at ht
  have hev := eventually_lt_of_limsup_lt ((le_max_left _ _).trans_lt ht)
    (isBoundedUnder_of_eventually_le (boxBound E))
  let S := fun n => PadicInt.toZModPow n '' E
  let V := fun n (i : S n) => {x : PadicInt p | PadicInt.toZModPow n x = i.val}
  let r := fun n : ℕ => ENNReal.ofReal ((p : ℝ)⁻¹ ^ n)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹) (inv_lt_one_of_one_lt₀ base_gt))
  have hc : ∀ n, E ⊆ ⋃ i, V n i := by
    intro n x hx
    exact Set.mem_iUnion.mpr ⟨⟨_, x, hx, rfl⟩, rfl⟩
  have hb := Measure.hausdorffMeasure_le_liminf_sum (a : ℝ) E r hr V
    (.of_forall fun n i => fiber_diam n i.val) (.of_forall hc)
  rw [ha] at hb
  apply ENNReal.one_lt_top.not_ge
  refine hb.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans (limsup_le_of_le (by isBoundedDefault) ?_))
  filter_upwards [hev, eventually_gt_atTop 0] with n h hn
  calc
    _ ≤ ∑ _ : S n, r n ^ (a : ℝ) :=
      Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (fiber_diam n i.val) a.2
    _ ≤ 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact weight_bound hn h

theorem dimH_le_packing (E : Set (PadicInt p)) : dimH E ≤ packingDim E := by
  refine le_iInf fun V => le_iInf fun h => (dimH_mono h).trans ?_
  rw [dimH_iUnion]
  exact iSup_mono fun i => dimH_le_box (V i)

end SignedPowerCriterionEquidistributionPositiveEntropy
