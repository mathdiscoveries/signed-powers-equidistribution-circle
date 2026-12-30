/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Run

/-!
# Periodic p-adic words and integer corrections

Repeating the base-p digits of a residue gives a rational p-adic
integer. At full periods, an interior residue provides a buffer at
both ends of the next longer prefix. This controls all incoming carries
simultaneously for each multiplier in the selected congruence class.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p ℓ : ℕ} [hp : Fact p.Prime]

theorem repeat_block (_hℓ : 0 < ℓ) (A : ℕ) (ha : A < p^ℓ) :
    ∃ z : PadicInt p, (∀ i, digit p z i = digit p (A : PadicInt p) (i % ℓ)) ∧
      (∀ n, z = ↑(PadicInt.toZModPow (ℓ*n) z).val + (p : PadicInt p)^(ℓ*n)*z) ∧
      z = ↑A + (p : PadicInt p)^ℓ*z ∧ (PadicInt.toZModPow ℓ z).val = A := by
  obtain ⟨z,hz⟩ := realize_digits (fun i => digit p (A : PadicInt p) (i % ℓ))
  have hd (n : ℕ) : z = ↑(PadicInt.toZModPow (ℓ*n) z).val + (p : PadicInt p)^(ℓ*n)*z := by
    obtain ⟨y,he,hy⟩ := digit_tail z (ℓ*n)
    have heq : y = z := by
      apply PadicInt.ext_of_toZModPow.mp
      intro k
      apply congr_digits
      intro i _
      rw [← hy, hz, hz, Nat.mul_add_mod]
    rwa [heq] at he
  have hv := congr_digits z (A : PadicInt p) ℓ fun i hi => by rw [hz, Nat.mod_eq_of_lt hi]
  have he : (PadicInt.toZModPow ℓ z).val = A := by
    rw [hv, map_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  exact ⟨z,hz,hd,by have h := hd 1; rw [mul_one,he] at h; exact h,he⟩

private theorem prefix_buffer {a A : ℕ} {z : PadicInt p}
    (ha : 0 < A) (hb : A < p^ℓ-1)
    (he : z = ↑(PadicInt.toZModPow a z).val + (p : PadicInt p)^a*z)
    (hv : (PadicInt.toZModPow ℓ z).val = A) :
    p^a ≤ (PadicInt.toZModPow (a+ℓ) z).val ∧
      (PadicInt.toZModPow (a+ℓ) z).val + p^a < p^(a+ℓ) := by
  let b := (PadicInt.toZModPow a z).val
  have hbl : b < p^a := ZMod.val_lt _
  have hlo : p^a ≤ b + p^a * A := by
    exact (Nat.le_mul_of_pos_right _ ha).trans (Nat.le_add_left _ _)
  have hhi : b + p^a * A + p^a < p^(a+ℓ) := by
    rw [pow_add]
    have h := Nat.mul_le_mul_left (p^a) (show A+2 ≤ p^ℓ by omega)
    rw [mul_add, mul_two] at h
    omega
  have hval : (PadicInt.toZModPow (a+ℓ) z).val = b + p^a * A := by
    obtain ⟨y,hy,_⟩ := digit_tail z ℓ
    rw [hv] at hy
    have hzero : PadicInt.toZModPow (a+ℓ) ((p : PadicInt p)^(a+ℓ)) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    have heq : z = ↑(b + p^a*A) + (p : PadicInt p)^(a+ℓ)*y := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_add (p : PadicInt p)]
      unfold b
      linear_combination he + (p : PadicInt p)^a * hy
    conv => lhs; rw [heq, map_add, map_natCast, map_mul, hzero, zero_mul, add_zero,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hval]
  exact ⟨hlo,hhi⟩

theorem repeated_carries (hℓ : 0 < ℓ) {A C : ℕ} (ha : 0 < A) (hb : A < p^ℓ-1)
    (hc : C < p^ℓ) :
    ∃ y : PadicInt p, (∀ i, digit p y i = digit p (C : PadicInt p) (i % ℓ)) ∧
    ∀ m : ℕ, m*C ≡ A [MOD p^ℓ-1] → ∃ n : ℕ, ∀ k ≤ m, ∀ j ≥ n,
      digit p ((m : PadicInt p)*y + k) j = digit p (A : PadicInt p) (j % ℓ) := by
  obtain ⟨y,hy,_,ey,_⟩ := repeat_block hℓ C hc
  obtain ⟨z,hz,hz',ez,hv⟩ := repeat_block hℓ A (hb.trans_le (Nat.sub_le _ _))
  refine ⟨y,hy,fun m hm => ?_⟩
  let P := p^ℓ-1
  let v := m*C / P
  have hv' : A + P*v = m*C := by
    have hmod : m*C % P = A := Eq.trans hm (Nat.mod_eq_of_lt hb)
    exact hmod ▸ Nat.mod_add_div (m*C) P
  have he : (m : PadicInt p)*y + v = z := by
    have hP : (P : PadicInt p) = (p : PadicInt p)^ℓ-1 := by
      unfold P
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    have hp' : (P : PadicInt p) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold P; omega)
    have hm' := congrArg (Nat.cast : ℕ → PadicInt p) hv'
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hP] at hm'
    apply mul_left_cancel₀ hp'
    rw [hP]
    linear_combination -(m : PadicInt p) * ey + ez + hm'
  let t := m+v
  have ht : m+v ≤ p^(ℓ*t) := by
    exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hp.out.two_le t).trans
      (Nat.pow_le_pow_right hp.out.pos (Nat.le_mul_of_pos_left _ hℓ)))
  obtain ⟨hlo,hhi⟩ := prefix_buffer ha hb (hz' t) hv
  refine ⟨ℓ*t+ℓ,fun k hk j hj => ?_⟩
  rw [show (m : PadicInt p)*y + k = z + k - v by linear_combination he,
    integer_correction z k v _ (by omega : v ≤ (PadicInt.toZModPow (ℓ*t+ℓ) z).val)
      ((Nat.add_le_add_left (hk.trans ((Nat.le_add_right m v).trans ht)) _).trans_lt hhi) j hj, hz]

end SignedPowerCriterionEquidistributionPositiveEntropy
