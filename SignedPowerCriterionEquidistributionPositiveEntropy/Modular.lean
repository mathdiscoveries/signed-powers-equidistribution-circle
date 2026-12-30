/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Definitions
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Finite windows in a p-adic product

The window at position j is an element of the residue ring modulo p^q.
Keeping the discarded prefix explicit gives the carry estimate and the
row-dependent transformation of the earliest window in Section 3.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p : ℕ} [hp : Fact p.Prime]

/-- Digits j through j+q−1 as a residue, with the digit at j least significant. -/
def window (j q : ℕ) (x : PadicInt p) : ZMod (p ^ q) :=
  ↑((PadicInt.toZModPow (j+q) x).val / p^j)

theorem split_residue (j q : ℕ) (x : PadicInt p) :
    (PadicInt.toZModPow j x).val + p^j * ((PadicInt.toZModPow (j+q) x).val / p^j) =
      (PadicInt.toZModPow (j+q) x).val := by
  rw [← PadicInt.cast_toZModPow j (j+q) (Nat.le_add_right _ _) x,
    ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_add_div]

theorem window_split (j q : ℕ) (x : PadicInt p) :
    ∃ y : PadicInt p, x = ↑(PadicInt.toZModPow j x).val + (p : PadicInt p)^j * y ∧
      window j q x = PadicInt.toZModPow q y := by
  have h : x - ↑(PadicInt.toZModPow (j+q) x).val ∈
      Ideal.span {(p : PadicInt p)^(j+q)} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simp
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
  refine ⟨↑((PadicInt.toZModPow (j+q) x).val / p^j) + (p : PadicInt p)^q * z, ?_, ?_⟩
  · rw [← split_residue j q x, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_add (p : PadicInt p)] at hz
    linear_combination hz
  · have hq : PadicInt.toZModPow q ((p : PadicInt p)^q) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    rw [map_add, map_mul, hq, zero_mul, add_zero, map_natCast]
    rfl

theorem window_prefix (j q a : ℕ) (ha : a < p^j) (y : PadicInt p) :
    window j q ((a : PadicInt p) + (p : PadicInt p)^j * y) = PadicInt.toZModPow q y := by
  have hj : PadicInt.toZModPow j ((p : PadicInt p)^j) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  obtain ⟨z,hz,hw⟩ := window_split j q ((a : PadicInt p) + (p : PadicInt p)^j * y)
  rw [map_add, map_natCast, map_mul, hj, zero_mul, add_zero, ZMod.val_natCast,
    Nat.mod_eq_of_lt ha] at hz
  have he := mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    (add_left_cancel hz)
  rw [hw, he]

theorem window_shift (j e q : ℕ) (x : PadicInt p) :
    window (j+e) q ((p : PadicInt p)^e * x) = window j q x := by
  obtain ⟨y,hy,hw⟩ := window_split j q x
  rw [hw, hy, mul_add, ← mul_assoc, ← pow_add, ← Nat.cast_pow, ← Nat.cast_mul,
    Nat.add_comm e j]
  apply window_prefix
  rw [pow_add, mul_comm (p^j)]
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hp.out.pos _)

theorem window_mul (j q : ℕ) (a x : PadicInt p) :
    window j q (a*x) = window j q (a * ((PadicInt.toZModPow j x).val : PadicInt p)) +
      PadicInt.toZModPow q a * window j q x := by
  obtain ⟨y,hy,hw⟩ := window_split j q x
  obtain ⟨z,hz,hw'⟩ := window_split j q (a * ((PadicInt.toZModPow j x).val : PadicInt p))
  have he : a*x = ↑(PadicInt.toZModPow j (a * ((PadicInt.toZModPow j x).val : PadicInt p))).val +
      (p : PadicInt p)^j * (z + a*y) := by
    linear_combination a * hy + hz
  rw [hw, hw', ← map_mul, ← map_add, he, window_prefix _ _ _ (ZMod.val_lt _)]

/-- The low residues alone determine the total carry in (5). -/
theorem window_sum {ι : Type*} [Fintype ι] (j q : ℕ) (x : ι → PadicInt p) (b : PadicInt p) :
    ∃ c : ℕ, c ≤ Fintype.card ι ∧ window j q (b + ∑ i, x i) =
      window j q b + (∑ i, window j q (x i)) + c := by
  let s := (PadicInt.toZModPow j b).val + ∑ i, (PadicInt.toZModPow j (x i)).val
  have hs : s < (Fintype.card ι + 1) * p^j := by
    rw [add_mul, one_mul, add_comm]
    apply add_lt_add_of_lt_of_le (ZMod.val_lt _)
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset ι))
      (fun i _ => (ZMod.val_lt (PadicInt.toZModPow j (x i))).le)
  refine ⟨s / p^j, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos _)).mpr hs), ?_⟩
  choose y hy hw using fun i => window_split j q (x i)
  obtain ⟨z,hz,hb⟩ := window_split j q b
  have he : b + ∑ i, x i = ↑(s % p^j) +
      (p : PadicInt p)^j * (z + (∑ i, y i) + ↑(s / p^j)) := by
    have hl : (↑(s % p^j) : PadicInt p) + (p : PadicInt p)^j * ↑(s / p^j) = ↑s := by
      exact_mod_cast Nat.mod_add_div s (p^j)
    have ht := congrArg (fun f : ι → PadicInt p => ∑ i, f i) (funext hy)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at ht
    conv at hl => rhs; unfold s; rw [Nat.cast_add, Nat.cast_sum]
    linear_combination hz + ht - hl
  simp only [he, window_prefix _ _ _ (Nat.mod_lt s (pow_pos hp.out.pos j)), map_add,
    map_sum, map_natCast, hb, hw]

/-- Section 3, equation (5), including the unshifted intercept. -/
theorem modular_error {ι : Type*} [Fintype ι] (v q : ℕ) (e : ι → ℕ) (he : ∀ i, e i ≤ v)
    (a : ι → PadicInt p) (m x b : PadicInt p) (hm : m = ∑ i, (p : PadicInt p)^(e i) * a i) :
    dist (ZMod.toAddCircle (window v q (m*x + b)))
      (ZMod.toAddCircle (window v q b) +
        ∑ i, ZMod.toAddCircle (window (v-e i) q (a i*x))) ≤
      (Fintype.card ι : ℝ) / (p : ℝ)^q := by
  obtain ⟨c,hc,hw⟩ := window_sum v q (fun i => (p : PadicInt p)^(e i) * (a i*x)) b
  have heq (i : ι) : window v q ((p : PadicInt p)^(e i) * (a i*x)) =
      window (v-e i) q (a i*x) := by
    simpa only [Nat.sub_add_cancel (he i)] using window_shift (v-e i) (e i) q (a i*x)
  rw [hm, Finset.sum_mul, add_comm]
  simp only [mul_assoc, hw, heq, map_add, map_sum, dist_eq_norm, add_sub_cancel_left,
    ZMod.toAddCircle_natCast, Nat.cast_pow]
  refine le_trans (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))) ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

end SignedPowerCriterionEquidistributionPositiveEntropy
