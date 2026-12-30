/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Repunits
public import SignedPowerCriterionEquidistributionPositiveEntropy.Periodic
public import SignedPowerCriterionEquidistributionPositiveEntropy.Windows

/-!
# Adjusting the first two digits of a periodic target

A multiple of p − 1 strictly between the endpoint blocks can be chosen
with the required high digits. The effect on the cycle mean is controlled
by one incomplete period and a bounded number of boundary windows.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {p d ℓ : ℕ} [hp : Fact p.Prime]

theorem adjust_two (hℓ : 2 ≤ ℓ) (y : PadicInt p) :
    ∃ A : ℕ, 0 < A ∧ A < p^ℓ-1 ∧ p-1 ∣ A ∧
      ∀ j, 2 ≤ j → j < ℓ → digit p (A : PadicInt p) j = digit p y j := by
  let a := (PadicInt.toZModPow ℓ y).val
  let b := a / p^2
  let B := p^2*b
  let h := p-1-B%(p-1)
  have hp1 := hp.out.one_lt
  have hsq : p < p^2 := by nlinarith
  have hh := Nat.mod_lt B (by omega : 0 < p-1)
  have hh' : 0 < h ∧ h+1 < p^2 := by unfold h; omega
  have hlow := Nat.mod_lt a (by omega : 0 < p^2)
  have ht : B + p^2 ≤ p^ℓ := by
    obtain ⟨k, hk⟩ := pow_dvd_pow p hℓ
    have ha : a < p^ℓ := ZMod.val_lt _
    have hb : b < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < p^2)).mpr
      (by rw [mul_comm, ← hk]; exact ha)
    rw [hk]
    simpa [B, mul_add] using Nat.mul_le_mul_left (p^2) (show b+1 ≤ k by omega)
  refine ⟨h + B, by omega, by omega, ?_, ?_⟩
  · have hB := Nat.mod_add_div B (p-1)
    exact ⟨1+B/(p-1), by rw [mul_add, mul_one]; unfold h; omega⟩
  · intro j hj hj'
    have he : PadicInt.toZModPow ℓ (a : PadicInt p) = PadicInt.toZModPow ℓ y := by
      rw [map_natCast, ZMod.natCast_zmod_val]
    rw [← digit_congr he j hj', show j = 2+(j-2) by omega]
    have had : a = a%p^2 + p^2*b := (Nat.mod_add_div _ _).symm
    conv_rhs => arg 2; rw [had]
    unfold B
    push_cast
    rw [suffix_digit 2 _ _ (by omega), suffix_digit 2 _ _ hlow]

theorem period_bound {n : ℕ} (hn : 0 < n) (u : ℕ → ℝ)
    (hu : ∀ i, u i ≤ 1) (hper : ∀ i, u (n+i) = u i) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∑ i ∈ range n, u i ≤ c*n) (N : ℕ) :
    ∑ i ∈ range N, u i ≤ c*N + n := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < n
    · refine (sum_le_sum (s := range N) (fun i _ => hu i)).trans ?_
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      exact (Nat.cast_le.mpr h.le).trans (le_add_of_nonneg_left (by positivity))
    have hN : N = n + (N-n) := by omega
    rw [hN, sum_range_add, Nat.cast_add]
    simp_rw [hper]
    linarith [ih (N-n) (by omega)]

/-- Control both boundary strips by applying the zero-interior estimate to a difference. -/
theorem compare_strips (u v : ℕ → ℝ) (n C : ℕ) (hu : ∀ i, u i ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (he : ∀ i, C ≤ i → i+C ≤ n → u i = v i) :
    ∑ i ∈ range n, u i ≤ ∑ i ∈ range n, v i + 2*(C : ℝ) := by
  have h := start_end_loss (fun i => u i - v i) n C
    (fun i => (sub_le_self _ (hv i)).trans (hu i))
    (fun i hi hi' => sub_eq_zero.mpr (he i hi hi'))
  rw [sum_sub_distrib] at h
  linarith

theorem adjusted_period (hd : 1 ≤ d) (W : Set (Fin d → Fin p))
    {c : ℝ} (hc : minCycleCost p W < c) (b : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ b < ℓ ∧ ∃ A : ℕ, 0 < A ∧ A < p^ℓ-1 ∧ p-1 ∣ A ∧
    ∑ j ∈ range ℓ, (if (fun i : Fin d => digit p (A : PadicInt p) ((j+i.val)%ℓ)) ∉ W
      then (1 : ℝ) else 0) ≤ c*ℓ := by
  obtain ⟨n, hn, _, w, hw⟩ := cycle_attained hd W
  obtain ⟨a, ha⟩ := exists_nat_gt (((n : ℝ)+2*↑(d+2)) / (c-minCycleCost p W))
  obtain ⟨ℓ, hℓ, hprime⟩ := Nat.exists_infinite_primes (a+b+2)
  obtain ⟨y, hy⟩ := realize_digits (fun j => w (j%n))
  obtain ⟨A, hA, hA', hdiv, he⟩ := adjust_two (ℓ := ℓ) (by omega) y
  refine ⟨ℓ, hprime, by omega, A, hA, hA', hdiv, ?_⟩
  let v := fun j => if (fun i : Fin d => w ((j+i.val)%n)) ∉ W then (1 : ℝ) else 0
  have hs : ∑ j ∈ range n, v j ≤ minCycleCost p W * n := by
    unfold v
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hw, div_mul_cancel₀ _ (by positivity)]
  have h1 := period_bound hn v (fun _ => by unfold v; split <;> simp)
    (fun i => by simp [v, add_assoc, Nat.add_mod_left]) (cycle_nonneg W) hs ℓ
  refine (compare_strips _ v ℓ (d+2) (fun _ => by split <;> simp)
    (fun _ => by unfold v; split <;> simp) ?_).trans ?_
  swap
  · have h2 := (div_lt_iff₀ (sub_pos.mpr hc)).mp
      (ha.trans_le (Nat.cast_le.mpr (by omega : a ≤ ℓ)))
    linarith
  · intro j hj hj'
    have hh : (fun i : Fin d => digit p (A : PadicInt p) ((j+i.val)%ℓ)) =
        fun i : Fin d => w ((j+i.val)%n) := by
      funext i
      rw [Nat.mod_eq_of_lt (by omega : j+i.val < ℓ), he _ (by omega) (by omega), hy]
    rw [hh]

end SignedPowerCriterionEquidistributionPositiveEntropy
