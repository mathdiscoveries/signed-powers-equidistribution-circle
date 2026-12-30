/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Free positions in quadratic blocks

The nth block occupies [L n², L (n+1)²). Its first k(2n+1)
positions are free. The schedule places every prefix of k n inputs
within the first L n positions of the output.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open scoped Classical


theorem quadratic_schedule {k L : ℕ} (hk : 0 < k) (hL : k ≤ L) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ n i, i < k*n → σ i < L*n) ∧
      (∀ n i, i < k*(2*n+1) → σ (k*n^2 + i) = L*n^2 + i) ∧
      ∀ n j, L*n^2 + k*(2*n+1) ≤ j → j < L*(n+1)^2 → j ∉ Set.range σ := by
  let σ (i : ℕ) := i + (L-k) * (i/k).sqrt^2
  have hs : StrictMono σ := by
    intro i j hij
    exact Nat.add_lt_add_of_lt_of_le hij (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.sqrt_le_sqrt (Nat.div_le_div_right hij.le)) _))
  have hb (n i : ℕ) (hi : i < k*n) : σ i < L*n := by
    have he : (i/k).sqrt^2 ≤ n := (Nat.sqrt_le' _).trans
      ((Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm]; exact hi)).le
    exact (Nat.add_lt_add_of_lt_of_le hi (Nat.mul_le_mul_left (L-k) he)).trans_eq
      (by rw [← add_mul, Nat.add_sub_of_le hL])
  have hpos (n i : ℕ) (hi : i < k*(2*n+1)) : σ (k*n^2 + i) = L*n^2 + i := by
    have he : n = ((k*n^2+i)/k).sqrt := by
      rw [Nat.eq_sqrt', Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hk]
      constructor
      · rw [mul_comm]; omega
      · rw [mul_comm _ k, show (n+1)^2 = n^2 + (2*n+1) by ring, mul_add]
        omega
    unfold σ
    rw [← he, add_right_comm, ← add_mul, Nat.add_sub_of_le hL]
  refine ⟨σ, hs, hb, hpos, ?_⟩
  rintro n _ hlo hhi ⟨i, rfl⟩
  have h1 := hpos n 0 (by positivity)
  have h2 := hpos (n+1) 0 (by positivity)
  simp only [add_zero] at h1 h2
  have hi : k*n^2 ≤ i := hs.le_iff_le.mp (by rw [h1]; omega)
  have hi' : i < k*(n+1)^2 := hs.lt_iff_lt.mp (by rw [h2]; exact hhi)
  rw [show (n+1)^2 = n^2 + (2*n+1) by ring, mul_add] at hi'
  have ht := hpos n (i-k*n^2) (by omega)
  rw [Nat.add_sub_of_le hi] at ht
  omega

end SignedPowerCriterionEquidistributionPositiveEntropy
