/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.DigitIndex
public import SignedPowerCriterionEquidistributionPositiveEntropy.TailPhase

/-!
# Circle truncation and carry error

The initial cutoff dominates all selected multipliers. At every later
position a block of reversed digits approximates the corresponding
circle value uniformly, including the error from the discarded tail.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p : ℕ} [hp : Fact p.Prime]

theorem truncation_error (n : ℕ) (z : UnitAddCircle) :
    dist z (ZMod.toAddCircle (digitIndex p n z : ZMod (p^n))) ≤ 1 / (p : ℝ)^n := by
  have hp0 := hp.out.pos
  have hn : 0 < (p : ℝ)^n := by positivity
  have hr := rep_range ((timesMap p)^[n] z)
  rw [rep_iterate] at hr
  rw [ZMod.toAddCircle_natCast, Nat.cast_pow, dist_eq_norm]
  have h : ‖((rep z - digitIndex p n z / (p : ℝ)^n : ℝ) : UnitAddCircle)‖ ≤
      ‖rep z - digitIndex p n z / (p : ℝ)^n‖ :=
    QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))
  rw [QuotientAddGroup.mk_sub, coe_rep] at h
  refine h.trans ?_
  rw [Real.norm_eq_abs, ← mul_le_mul_iff_right₀ hn, mul_div_cancel₀ _ hn.ne',
    ← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub, mul_div_cancel₀ _ hn.ne', abs_le]
  constructor <;> linarith

theorem low_error (v q : ℕ) (x : PadicInt p) :
    dist (ZMod.toAddCircle (PadicInt.toZModPow (v+q) x))
      (ZMod.toAddCircle (window v q x)) ≤ 1 / (p : ℝ)^q := by
  have hp0 := hp.out.pos
  have h := window_tail 0 v q x
  have hw : window 0 (v+q) x = PadicInt.toZModPow (v+q) x := by simp [window]
  rw [hw, zero_add] at h
  rw [h,dist_eq_norm,add_sub_cancel_right]
  refine le_trans (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))) ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_add, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_one (by positivity)]
  exact_mod_cast (ZMod.val_lt (window 0 v x)).le

theorem orbit_error {m v q r : ℕ} (hm : m ≤ p^v) (e : Fin r → ℕ)
    (he : ∀ i, e i ≤ v) (a : Fin r → PadicInt p)
    (ha : (m : PadicInt p) = ∑ i, (p : PadicInt p)^(e i) * a i)
    (n : ℕ) (z : UnitAddCircle) :
    dist (timesMap m ((timesMap p)^[n] z)) (∑ b, ZMod.toAddCircle (window (v-e b) q
      (a b * (digitIndex p (n+(v+q)) z : PadicInt p)))) ≤ ((r : ℝ)+2)/(p : ℝ)^q := by
  let x : PadicInt p := digitIndex p (n+(v+q)) z
  have h := modular_error v q e he a m x 0 ha
  have hz : window v q (0 : PadicInt p) = 0 := by simp [window]
  rw [add_zero,hz,map_zero,zero_add,Fintype.card_fin] at h
  have hp0 := hp.out.pos
  have hs : dist (timesMap m ((timesMap p)^[n] z))
      (ZMod.toAddCircle (PadicInt.toZModPow (v+q) ((m : PadicInt p)*x))) ≤
      1 / (p : ℝ)^q := by
    unfold x
    rw [map_mul, map_natCast, index_residue, ← nsmul_eq_mul, map_nsmul,
      timesMap, dist_eq_norm, ← smul_sub]
    refine norm_nsmul_le.trans ?_
    rw [← dist_eq_norm]
    refine (mul_le_mul (show (m : ℝ) ≤ (p : ℝ)^v by exact_mod_cast hm)
      (truncation_error _ _) dist_nonneg (by positivity)).trans ?_
    rw [pow_add]
    field_simp
    exact le_rfl
  refine (dist_triangle _ _ _).trans ((add_le_add hs
    ((dist_triangle _ _ _).trans (add_le_add (low_error v q _) h))).trans ?_)
  exact le_of_eq (by ring)

end SignedPowerCriterionEquidistributionPositiveEntropy
