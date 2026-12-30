/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.PeriodicWindows

/-!
# Frequency with periodic prescribed digits

A strict budget margin absorbs the incomplete final run, as in the
zero-word construction, and the incomplete periods in all earlier runs.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

theorem periodic_budget {p d k L m ℓ T A : ℕ} [Fact p.Prime] (hk : 0 < k) (hL : k ≤ L)
    {σ : ℕ → ℕ} (hpos : ∀ n i, i < k*(2*n+1) → σ (k*n^2 + i) = L*n^2 + i)
    (hgap : ∀ n j, L*n^2 + k*(2*n+1) ≤ j → j < L*(n+1)^2 → j ∉ Set.range σ)
    (hd : 1 ≤ d) {W : Set (Fin d → Fin p)} {x y z : PadicInt p} {c : ℝ}
    (hℓ : 0 < ℓ) (hkℓ : ℓ ∣ k) (hLℓ : ℓ ∣ L) (hc : 0 ≤ c)
    (hs : ∑ j ∈ range ℓ, (if (fun i : Fin d => digit p (A : PadicInt p) ((j+i.val)%ℓ)) ∉ W
      then (1 : ℝ) else 0) ≤ c*ℓ)
    (hy : ∀ i, digit p y i = digit p y (i%ℓ))
    (ht : ∀ a ≤ m, ∀ j ≥ T, digit p ((m : PadicInt p)*y + a) j =
      digit p (A : PadicInt p) (j % ℓ))
    (hx : ∀ j, j ∉ Set.range σ → digit p x j = digit p y j)
    (hz : ∀ i, digit p z i = digit p ((m : PadicInt p) * x) (σ i))
    {V δ : ℝ} (hv : upperCost p W z < V) (hv0 : 0 ≤ V) (hδ : (k : ℝ)*V + c*↑(L-k) < L*δ) :
    upperCost p W ((m : PadicInt p)*x) ≤ δ := by
  have hl := hk.trans_le hL
  have hδ0 : 0 < δ := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hδ)
    (Nat.cast_nonneg _)
  obtain ⟨a, ha⟩ := eventually_atTop.1 (full_prefix_bound hd hv)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (absorb_linear (by positivity)
    (by positivity : 0 ≤ 3 * (↑(T+d) : ℝ) + ℓ) (by positivity : 0 ≤ V*d) hδ)
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_le _ (x := (0 : ℝ))
    intro n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop (L*(max a b)^2), eventually_ge_atTop 1] with N hN hN1
  let n := (N/L).sqrt
  have hn : max a b ≤ n := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hl).mpr
    (by rw [mul_comm]; exact hN))
  have hn1 : L*n^2 ≤ N := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hl).mp (Nat.sqrt_le' _)
  have hn2 : N < L*(n+1)^2 := by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_sqrt' _)
  have h1 := periodic_word_count hL hpos hgap hℓ hkℓ hLℓ hc hs hy ht hx hz (n+1)
  have h2 := ha (k*(n+1)^2) ((le_trans (le_max_left a b) hn).trans
    ((Nat.le_succ n).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ hk))))
  have h3 := hb n ((le_max_right a b).trans hn)
  have h4 := mul_le_mul_of_nonneg_right
    (show (L : ℝ)*n^2 ≤ N by exact_mod_cast hn1) hδ0.le
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < N)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h1
  refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (range_mono
    (show N+1-d ≤ L*(n+1)^2 by omega))))) (h1.trans ?_)
  push_cast at h2
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [h2, h3, h4]

end SignedPowerCriterionEquidistributionPositiveEntropy
