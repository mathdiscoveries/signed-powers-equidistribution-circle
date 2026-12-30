/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Character
public import SignedPowerCriterionEquidistributionPositiveEntropy.Weyl

/-!
# The last digits of a product window

Splitting the window into two parts separates the fixed phase at a finer
prefix from the character of the remaining block, with the original
integer frequency.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p : ℕ} [hp : Fact p.Prime]

theorem shifted_suffix (j k L : ℕ) (x y : PadicInt p)
    (hy : x = ↑(PadicInt.toZModPow j x).val + (p : PadicInt p)^j * y) :
    window (j+k) L x = window k L y := by
  obtain ⟨z,hz,hw⟩ := window_split k L y
  let a := (PadicInt.toZModPow j x).val
  let b := (PadicInt.toZModPow k y).val
  have ha : a < p^j := ZMod.val_lt _
  have hb : b < p^k := ZMod.val_lt _
  have hl : a + p^j * b < p^(j+k) := by
    rw [pow_add]
    have h := Nat.mul_le_mul_left (p^j) hb
    rw [Nat.mul_succ] at h
    omega
  have he : x = ↑(a + p^j * b) + (p : PadicInt p)^(j+k) * z := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_add (p : PadicInt p)]
    unfold a b
    linear_combination hy + (p : PadicInt p)^j * hz
  rw [hw, he, window_prefix _ _ _ hl]

theorem window_tail (j k L : ℕ) (x : PadicInt p) :
    ZMod.toAddCircle (window j (k+L) x) =
      ↑(((window j k x).val : ℝ) / (p : ℝ)^(k+L)) +
        ZMod.toAddCircle (window (j+k) L x) := by
  obtain ⟨y,hy,hw⟩ := window_split j (k+L) x
  have hw' : window j k x = PadicInt.toZModPow k y := by
    conv => lhs; rw [hy]
    exact window_prefix _ _ _ (ZMod.val_lt _) _
  rw [shifted_suffix j k L x y hy, hw, hw', ZMod.toAddCircle_apply, ZMod.toAddCircle_apply,
    ← AddCircle.coe_add, Nat.cast_pow, Nat.cast_pow]
  have h : ((PadicInt.toZModPow k y).val : ℕ) + p^k * (window k L y).val =
      (PadicInt.toZModPow (k+L) y).val := by
    have ht : (PadicInt.toZModPow (k+L) y).val / p^k < p^L := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos _), mul_comm, ← pow_add]
      exact ZMod.val_lt _
    rw [window, ZMod.val_natCast, Nat.mod_eq_of_lt ht,
      ← PadicInt.cast_toZModPow k (k+L) (Nat.le_add_right _ _) y,
      ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_add_div]
  rw [← h, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_add (p : ℝ)]
  congr 1
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp

theorem window_character {N : ℕ} [NeZero N] (h : ℤ) (z : ZMod N) :
    fourier h (ZMod.toAddCircle z) = ZMod.stdAddChar ((h : ZMod N) * z) := by
  rw [fourier_apply, ← map_zsmul, zsmul_eq_mul]
  rfl

open scoped Real in
/-- The coefficients are arbitrary p-adic units. For each final block
the representative can have any digits beyond the end of the window. -/
theorem window_contraction {L v : ℕ} (j k : ℕ) (h : ℤ) (hh : h ≠ 0)
    (hv : padicValNat p h.natAbs ≤ v) (a : PadicInt p) (ha : IsUnit a)
    (x : ZMod (p^L) → PadicInt p) (r : ZMod (p^(j+k)))
    (hr : ∀ u, PadicInt.toZModPow (j+k) (x u) = r)
    (hx : ∀ u, window (j+k) L (x u) = u)
    (w : ZMod (p^L) → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (α : ℝ)
    (hg : ∀ S : Finset (ZMod (p^L)), S.card ≤ p^v → ∑ i ∈ S, w i ≤ 1 - α) :
    ‖∑ u, (w u : ℂ) * fourier h (ZMod.toAddCircle (window j (k+L) (a * x u)))‖ ≤
      1 - α / 2 * (1 - Real.cos (2 * π / ((p : ℝ)^L))) := by
  let b := window (j+k) L (a * (r.val : PadicInt p))
  let c := fourier h (↑(((window j k (a * x 0)).val : ℝ) / (p : ℝ)^(k+L)) : UnitAddCircle)
  have hc : ‖c‖ = 1 := Circle.norm_coe _
  have he (u : ZMod (p^L)) :
      fourier h (ZMod.toAddCircle (window j (k+L) (a * x u))) =
      c * ZMod.stdAddChar ((h : ZMod (p^L)) * (PadicInt.toZModPow L a * u + b)) := by
    have hlo : window j k (a * x u) = window j k (a * x 0) := by
      simp only [window, map_mul, hr]
    have hadd (t s : UnitAddCircle) : fourier h (t+s) = fourier h t * fourier h s := by
      simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rw [window_tail, hlo, hadd, window_character, window_mul (j+k) L a, hr, hx,
      add_comm _ (PadicInt.toZModPow L a * u)]
  simp_rw [he, ← mul_assoc, mul_comm (_ : ℂ) c, mul_assoc]
  rw [← Finset.mul_sum, norm_mul, hc, one_mul]
  exact block_contraction h hh hv _ b (ha.map _) w hw hs α hg

end SignedPowerCriterionEquidistributionPositiveEntropy
