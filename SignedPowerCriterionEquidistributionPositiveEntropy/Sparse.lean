/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Carry
public import SignedPowerCriterionEquidistributionPositiveEntropy.Position

/-!
# Sparse prefixes after multiplication

Truncating a sparse code at the next block boundary represents its
multiple by a sum with one copy of the multiplier expansion per block.
A factor of two absorbs the last incomplete block.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p L R m : ℕ} [hp : Fact p.Prime]

private theorem sparse_product {y : PadicInt p} {a : ℕ → ℕ}
    (hy : ∀ n, (PadicInt.toZModPow (L*n) y).val = ∑ i ∈ Finset.range n, p^(a i))
    {n N r : ℕ} (hle : N ≤ L*n) (e : Fin r → ℕ) (b : Fin r → Bool)
    (he : ∑ i, summand p (e i) (b i) = (m : ℤ)) :
    PadicInt.toZModPow N ((m : PadicInt p) * y) =
      ∑ i : Fin r × Fin n, (summand p (e i.1 + a i.2.val) (b i.1) : ZMod (p^N)) := by
  have hy' : PadicInt.toZModPow N y = ∑ i : Fin n, (p : ZMod (p^N))^(a i.val) := by
    rw [← PadicInt.cast_toZModPow _ _ hle, ZMod.cast_eq_val, hy, Nat.cast_sum]
    simp only [Nat.cast_pow]
    exact (Fin.sum_univ_eq_sum_range (fun i => (p : ZMod (p^N))^(a i)) n).symm
  have hm := congrArg (fun z : ℤ => (z : ZMod (p^N))) he
  simp only [Int.cast_sum, Int.cast_natCast] at hm
  rw [map_mul, map_natCast, hy', ← hm, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by cases b i <;> simp [summand, pow_add]

theorem sparse_upperCost (hL : 0 < L) {y : PadicInt p} {a : ℕ → ℕ}
    (hy : ∀ n, (PadicInt.toZModPow (L*n) y).val = ∑ i ∈ Finset.range n, p^(a i))
    (hm : signedPowerWeight p (m : ℤ) ≤ R) :
    upperCost p (diagonalPairs p) ((m : PadicInt p) * y) ≤
      2 * R * ((p : ℝ) * (1 - (p : ℝ)⁻¹)⁻¹) / L := by
  obtain ⟨e, b, he⟩ := signed_exists p (m : ℤ)
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_le _ (x := (0 : ℝ))
    intro n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop L] with N hN
  have hN0 : 0 < N := hL.trans_le hN
  let n := N/L + 1
  have hle : N ≤ L*n := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)).le
  have hnl : n * L ≤ 2*N := by
    rw [show n = N/L + 1 from rfl, add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hN
  have hc := change_count (fun i : Fin (signedPowerWeight p m) × Fin n => e i.1 + a i.2.val)
    (fun i => b i.1) ((m : PadicInt p) * y) N (sparse_product hy hle e b he)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hc
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hw : 0 ≤ (p : ℝ) * (1 - (p : ℝ)⁻¹)⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr
      (inv_lt_one_of_one_lt₀ hp1).le))
  simp only [diagonalPairs, Set.mem_ofPred_eq, Fin.val_zero, Fin.val_one, add_zero]
  refine (div_le_div_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ N)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnr : (n : ℝ) * L ≤ 2*N := by exact_mod_cast hnl
  have hm' : (signedPowerWeight p m : ℝ) ≤ R := by exact_mod_cast hm
  exact le_trans (le_of_eq (by ring : _ = (↑(signedPowerWeight p m) * ((n : ℝ)*L)) *
      ((p : ℝ) * (1 - (p : ℝ)⁻¹)⁻¹)))
    ((mul_le_mul_of_nonneg_right (mul_le_mul hm' hnr (by positivity) (by positivity)) hw).trans_eq
      (by ring))

end SignedPowerCriterionEquidistributionPositiveEntropy
