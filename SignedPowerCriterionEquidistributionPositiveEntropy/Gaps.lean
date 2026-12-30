/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Free

/-!
# Zero runs in products

After a bounded initial portion, each prescribed zero run remains
zero under multiplication by a fixed natural number.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p : ℕ} [hp : Fact p.Prime]

theorem zero_run {a b : ℕ} (x : PadicInt p) (m j : ℕ)
    (hz : ∀ i, a ≤ i → i < b → digit p x i = 0)
    (hlo : a+m ≤ j) (hhi : j < b) : digit p ((m : PadicInt p) * x) j = 0 := by
  let z := (PadicInt.toZModPow a x).val
  have hz' : z < p^a := ZMod.val_lt _
  have hn : PadicInt.toZModPow (j+1) x = PadicInt.toZModPow (j+1) (z : PadicInt p) := by
    apply congr_digits
    intro i hi
    by_cases ha : i < a
    · exact digit_congr (n := a) (by simp [z]) i ha
    · rw [hz i (by omega) (by omega)]
      have he := hz'.trans_le (Nat.pow_le_pow_right hp.out.pos (le_of_not_gt ha))
      apply Fin.ext
      simp [digit, ZMod.val_natCast, Nat.mod_eq_of_lt
        (he.trans_le (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ _))), Nat.div_eq_of_lt he]
  have hm : m < p^m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.out.two_le m)
  have hsmall : m*z < p^j := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right hp.out.pos hlo)
    rw [pow_add, mul_comm (p^a)]
    exact Nat.mul_lt_mul_of_lt_of_le hm hz'.le (pow_pos hp.out.pos _)
  apply Fin.ext
  simp only [digit, map_mul, hn, map_natCast, ← Nat.cast_mul, ZMod.val_natCast,
    Nat.mod_eq_of_lt (hsmall.trans_le (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ _))),
    Nat.div_eq_of_lt hsmall, Nat.zero_mod, Fin.val_zero]

end SignedPowerCriterionEquidistributionPositiveEntropy
