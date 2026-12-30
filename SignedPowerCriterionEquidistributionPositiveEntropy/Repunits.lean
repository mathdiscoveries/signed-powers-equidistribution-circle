/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Repeated
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Prime periods for finite prime support

For a prime period longer than all primes in the support, the geometric
sum is a unit modulo each of those primes. This leaves only the factor
p − 1 to account for in selecting a common input block.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {p ℓ : ℕ}

/-- The choice of period eliminates the need to strip prime powers from the repunit. -/
theorem repunit_coprime (hℓ : ℓ.Prime) {m : ℕ}
    (hs : ∀ q : ℕ, q.Prime → q ∣ m → q < ℓ) :
    Nat.Coprime m (∑ i ∈ range ℓ, p^i) := by
  refine Nat.coprime_of_dvd fun q hq hm hd => ?_
  let : Fact q.Prime := ⟨hq⟩
  have hlt := hs q hq hm
  have hz : (∑ i ∈ range ℓ, (p : ZMod q)^i) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he : (p : ZMod q)^ℓ = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hz, zero_mul]
  have hn : (p : ZMod q) ≠ 0 := fun h => by
    rw [h, zero_pow hℓ.ne_zero] at he
    exact zero_ne_one he
  have ho := orderOf_le_of_pow_eq_one (Nat.sub_pos_of_lt hq.one_lt)
    (ZMod.pow_card_sub_one_eq_one hn)
  have hp : (p : ZMod q) = 1 := by
    rcases (Nat.dvd_prime hℓ).mp (orderOf_dvd_of_pow_eq_one he) with h|h
    · exact orderOf_eq_one_iff.mp h
    · omega
  have hdiv : q ∣ ℓ := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [hp] using hz)
  rcases (Nat.dvd_prime hℓ).mp hdiv with h|h
  · exact hq.ne_one h
  · omega

/-- One preimage block works throughout an infinite residue class of multipliers. -/
theorem common_preimage [hp : Fact p.Prime] (hℓ : ℓ.Prime) {M : Set ℕ} (hM : M.Infinite)
    (hs : ∀ m ∈ M, ∀ q : ℕ, q.Prime → q ∣ m → q < ℓ)
    {A : ℕ} (ha : p-1 ∣ A) :
    ∃ N ⊆ M, N.Infinite ∧ ∃ C : ℕ, C < p^ℓ ∧ ∀ m ∈ N, m*C ≡ A [MOD p^ℓ-1] := by
  obtain ⟨b, rfl⟩ := ha
  let H := ∑ i ∈ range ℓ, p^i
  have he : H * (p-1) = p^ℓ-1 := geom_sum_mul_of_one_le hp.out.one_le ℓ
  have hpow : 1 < p^ℓ := one_lt_pow₀ hp.out.one_lt hℓ.ne_zero
  let : NeZero H := ⟨fun h => by rw [h, zero_mul] at he; omega⟩
  let : Infinite M := Set.infinite_coe_iff.mpr hM
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber (fun m : M => (m.val : ZMod H))
  let N := {m ∈ M | (m : ZMod H) = a}
  have hn : N.Infinite := by
    have hi := (Set.infinite_coe_iff.mp ha).image (f := fun m : M => m.val)
      (Subtype.val_injective.injOn)
    exact hi.mono (by rintro _ ⟨m, hm, rfl⟩; exact ⟨m.property, hm⟩)
  obtain ⟨m, hm, hma⟩ := hn.nonempty
  have hu : IsUnit a := hma ▸ (ZMod.isUnit_iff_coprime m H).mpr (repunit_coprime hℓ (hs m hm))
  let z := (↑(hu.unit⁻¹) : ZMod H) * b
  refine ⟨N, fun _ h => h.1, hn, z.val * (p-1), ?_, ?_⟩
  · have ht := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt z) (Nat.sub_pos_of_lt hp.out.one_lt)
    rw [he] at ht
    omega
  · rintro r ⟨_, hr⟩
    have h : r * z.val ≡ b [MOD H] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, hr]
      simp [z, ← mul_assoc]
    rw [← he, ← mul_assoc, mul_comm (p-1) b]
    exact h.mul_right' _

end SignedPowerCriterionEquidistributionPositiveEntropy
