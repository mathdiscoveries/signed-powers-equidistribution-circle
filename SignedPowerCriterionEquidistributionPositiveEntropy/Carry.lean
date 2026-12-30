/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Prefix
public import SignedPowerCriterionEquidistributionPositiveEntropy.Signed

/-!
# Adjacent changes of a signed sum

For a change at position j the terms of exponent at most j+1 must
have total absolute weight at least p^j. Charging their normalized
weights to those positions bounds the number of changes independently
of the exponents.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p : ℕ} [hp : Fact p.Prime]

private theorem small_digit (z : ℤ) (j : ℕ) (hz : |z| < (p : ℤ)^j) :
    (digit p (z : PadicInt p) j).val = if z < 0 then p-1 else 0 := by
  have hpow := pow_le_pow_right₀ hp.out.one_le (Nat.le_succ j)
  simp only [digit, map_intCast]
  cases z with
  | ofNat n =>
    have hn : n < p ^ j := by simp at hz; exact_mod_cast hz
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hn.trans_le hpow), Nat.div_eq_of_lt hn]
  | negSucc n =>
    have hn : n+1 < p ^ j := by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by omega)] at hz
      exact_mod_cast hz
    have hval : ((↑(n+1) : ZMod (p^(j+1)))).val = n+1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hn.trans_le hpow)]
    have : NeZero ((↑(n+1) : ZMod (p^(j+1)))) :=
      ⟨fun h => by rw [h, ZMod.val_zero] at hval; omega⟩
    rw [ite_eq_left (by omega), Int.negSucc_eq, Int.cast_neg, ← Nat.cast_add_one, Int.cast_natCast,
      ZMod.val_neg_of_ne_zero, hval]
    have hdiv : (p ^ (j+1) - (n+1)) / p ^ j = p-1 := by
      have hpos := hp.out.pos
      have hm : p ^ (j+1) = p * p^j := pow_succ' _ _
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul (pow_pos hpos _), show (p-1).succ = p by omega, ← hm]
        exact Nat.sub_lt (pow_pos hpos _) (Nat.succ_pos n)
      · rw [Nat.le_div_iff_mul_le (pow_pos hpos _), Nat.sub_mul, one_mul, ← hm]
        omega
    rw [hdiv, Nat.mod_eq_of_lt (Nat.sub_lt hp.out.pos Nat.one_pos)]

omit hp in
private theorem high_vanish {e n : ℕ} (h : n ≤ e) (b : Bool) :
    (summand p e b : ZMod (p^n)) = 0 := by
  have hz : (p : ZMod (p^n))^e = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  cases b <;> simp [summand, hz]

private theorem change_weight {ι : Type} [Fintype ι] (e : ι → ℕ) (b : ι → Bool)
    (x : PadicInt p) (j : ℕ) (h : PadicInt.toZModPow (j+2) x =
      ∑ i, (summand p (e i) (b i) : ZMod (p^(j+2))))
    (hne : digit p x j ≠ digit p x (j+1)) :
    1 ≤ ∑ i, if e i ≤ j+1 then (p : ℝ)^(e i) / (p : ℝ)^j else 0 := by
  let I := Finset.univ.filter fun i => e i ≤ j+1
  let z : ℤ := ∑ i ∈ I, summand p (e i) (b i)
  have he : PadicInt.toZModPow (j+2) x = PadicInt.toZModPow (j+2) (z : PadicInt p) := by
    rw [h, map_intCast]
    simp only [z, Int.cast_sum]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni =>
      high_vanish (by simp at hni; omega) (b i)).symm
  have hl : (p : ℤ)^j ≤ |z| := by
    by_contra! hz
    apply hne
    rw [digit_congr he j (by omega), digit_congr he (j+1) (by omega)]
    apply Fin.ext
    rw [small_digit z j hz, small_digit z (j+1)
      (hz.trans_le (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (Nat.le_succ _)))]
  have hb : (p : ℤ)^j ≤ ∑ i ∈ I, (p : ℤ)^(e i) := by
    refine hl.trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    exact Finset.sum_le_sum fun i _ => by cases b i <;> simp [summand, abs_of_nonneg]
  rw [← Finset.sum_filter, ← Finset.sum_div, one_le_div (pow_pos (by exact_mod_cast hp.out.pos) _)]
  exact_mod_cast hb

private theorem charge (p e N : ℕ) (hp : p.Prime) :
    (∑ j ∈ Finset.range N, if e ≤ j+1 then (p : ℝ)^e / (p : ℝ)^j else 0) ≤
      (p : ℝ) * (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  let I := (Finset.range N).filter fun j => e ≤ j+1
  let f (j : ℕ) := j+1-e
  have hi : Set.InjOn f ↑I := by
    intro a ha b hb hab
    simp [I] at ha hb
    unfold f at hab
    omega
  have ht := hasSum_geometric_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1)
  rw [← Finset.sum_filter]
  calc
    _ = (p : ℝ) * ∑ j ∈ I.image f, ((p : ℝ)⁻¹)^j := by
      rw [Finset.sum_image hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have he := (Finset.mem_filter.mp hj).2
      rw [inv_pow, ← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity),
        ← pow_add, ← pow_succ', show e + f j = j+1 by unfold f; omega]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((ht.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq ht.tsum_eq) hp0.le

/-- This estimate replaces the carry analysis in the diagonal converse. -/
theorem change_count {ι : Type} [Fintype ι] (e : ι → ℕ) (b : ι → Bool)
    (x : PadicInt p) (N : ℕ) (h : PadicInt.toZModPow N x =
      ∑ i, (summand p (e i) (b i) : ZMod (p^N))) :
    (((Finset.range (N+1-2)).filter fun j => digit p x j ≠ digit p x (j+1)).card : ℝ) ≤
      Fintype.card ι * ((p : ℝ) * (1 - (p : ℝ)⁻¹)⁻¹) := by
  let S := Finset.range (N+1-2)
  let w (i : ι) (j : ℕ) := if e i ≤ j+1 then (p : ℝ)^(e i) / (p : ℝ)^j else 0
  calc
    _ = ∑ j ∈ S, if digit p x j ≠ digit p x (j+1) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]; simp [S]
    _ ≤ ∑ j ∈ S, ∑ i, w i j := by
      refine Finset.sum_le_sum fun j hj => ?_
      split
      · rename_i hne
        apply change_weight e b x j _ hne
        have hle : j+2 ≤ N := by simp [S] at hj; omega
        rw [← PadicInt.cast_toZModPow (j+2) N hle x, h, ← ZMod.castHom_apply (h := pow_dvd_pow p hle), map_sum]
        simp only [map_intCast]
      · unfold w
        exact Finset.sum_nonneg fun i _ => by split <;> positivity
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa [S, w] using Finset.sum_le_sum (s := (Finset.univ : Finset ι))
        (fun i _ => charge p (e i) (N+1-2) hp.out)

end SignedPowerCriterionEquidistributionPositiveEntropy
