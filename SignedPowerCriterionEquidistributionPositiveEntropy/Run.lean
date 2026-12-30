/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.TailPhase
public import SignedPowerCriterionEquidistributionPositiveEntropy.Free

/-!
# Reading a prescribed run after multiplication

An input interval with fixed digits induces a segment of the product of
the prescribed sequence, offset by a carry from the lower input digits.
The carry lies in a fixed finite range independent of the interval.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p : ℕ} [hp : Fact p.Prime]

theorem suffix_digit (a i b : ℕ) (hb : b < p^a) (y : PadicInt p) :
    digit p ((b : PadicInt p) + (p : PadicInt p)^a*y) (a+i) = digit p y i := by
  let x := (b : PadicInt p) + (p : PadicInt p)^a*y
  have he : x = ↑(PadicInt.toZModPow a x).val + (p : PadicInt p)^a*y := by
    have hz : PadicInt.toZModPow a ((p : PadicInt p)^a) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simp [x, hz, ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  have h := congrArg ZMod.val (shifted_suffix a i 1 x y he)
  simp only [window, ZMod.val_natCast, pow_one] at h
  exact Fin.ext h

theorem digit_tail (x : PadicInt p) (a : ℕ) :
    ∃ y : PadicInt p, x = ↑(PadicInt.toZModPow a x).val + (p : PadicInt p)^a*y ∧
      ∀ i, digit p x (a+i) = digit p y i := by
  obtain ⟨y,he,_⟩ := window_split a 1 x
  refine ⟨y, he, fun i => ?_⟩
  conv => lhs; rw [he]
  exact suffix_digit _ _ _ (ZMod.val_lt _) _

theorem prescribed_run (m a n : ℕ) (x y : PadicInt p)
    (h : ∀ i < n, digit p x (a+i) = digit p y i) :
    ∃ k : ℕ, k ≤ m ∧ ∀ i < n, digit p ((m : PadicInt p)*x) (a+i) =
      digit p ((m : PadicInt p)*y + k) i := by
  obtain ⟨z,hz,hd⟩ := digit_tail x a
  have he := congr_digits z y n fun i hi => (hd i).symm.trans (h i hi)
  let t := m * (PadicInt.toZModPow a x).val
  have ht : t ≤ m*p^a := Nat.mul_le_mul_left _ (ZMod.val_lt _).le
  have hpa := pow_pos hp.out.pos a
  have hk : t / p^a ≤ m :=
    (Nat.div_le_div_right ht).trans (Nat.mul_div_cancel m hpa).le
  refine ⟨t / p^a,hk,fun i hi => ?_⟩
  have hs : (m : PadicInt p)*x = ↑(t % p^a) + (p : PadicInt p)^a *
      ((m : PadicInt p)*z + ↑(t / p^a)) := by
    have hl : (↑(t % p^a) : PadicInt p) + (p : PadicInt p)^a * ↑(t / p^a) = ↑t := by
      exact_mod_cast Nat.mod_add_div t (p^a)
    conv at hl => rhs; unfold t; rw [Nat.cast_mul]
    linear_combination (m : PadicInt p) * hz - hl
  rw [hs, suffix_digit _ _ _ (Nat.mod_lt _ hpa)]
  exact digit_congr (n := n) (by rw [map_add, map_mul, he, map_add, map_mul]) _ hi

/-- This step in the carry argument confines a correction to the first n digits.
The periodic construction in `repeated_carries` supplies the two residue bounds. -/
theorem integer_correction (x : PadicInt p) (u v : ℕ) (n : ℕ)
    (hlo : v ≤ (PadicInt.toZModPow n x).val)
    (hhi : (PadicInt.toZModPow n x).val + u < p^n) :
    ∀ j ≥ n, digit p (x + u - v) j = digit p x j := by
  obtain ⟨y,hy,hd⟩ := digit_tail x n
  intro j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  let b := (PadicInt.toZModPow n x).val + u - v
  have hb : b < p^n := (Nat.sub_le _ _).trans_lt hhi
  have he : x + u - v = (b : PadicInt p) + (p : PadicInt p)^n*y := by
    unfold b
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    linear_combination hy
  rw [he, suffix_digit _ _ _ hb, hd]

end SignedPowerCriterionEquidistributionPositiveEntropy
