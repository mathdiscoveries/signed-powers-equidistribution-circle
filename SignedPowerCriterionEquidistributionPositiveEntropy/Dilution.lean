/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Windows

/-!
# Frequency under insertion of zero runs

Pass from estimates on complete blocks to arbitrary prefix lengths.
A strict margin in the budget absorbs the linear boundary error and
the incomplete last block.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

theorem absorb_linear {A B D E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hlt : A < E) :
    ∀ᶠ n : ℕ in atTop, A*((n : ℝ)+1)^2 + D + ((n : ℝ)+1)*B ≤ E*n^2 := by
  obtain ⟨b, hb⟩ := exists_nat_gt ((3*A + D + 2*B) / (E-A))
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 1] with n hn h1
  have hn' : (b : ℝ) ≤ n := by exact_mod_cast hn
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h := (div_lt_iff₀ (sub_pos.mpr hlt)).mp (hb.trans_le hn')
  nlinarith [mul_lt_mul_of_pos_right h (by linarith : (0 : ℝ) < n),
    mul_nonneg (by linarith : 0 ≤ A+D+B) (sub_nonneg.mpr h1')]

theorem full_prefix_bound {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {W : Set (Fin d → Fin p)} {z : PadicInt p} {V : ℝ} (hz : upperCost p W z < V) :
    ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n,
      if (fun i : Fin d => digit p z (j+i.val)) ∉ W then (1 : ℝ) else 0) ≤
      V * (↑n + (d : ℝ)) := by
  let F (N : ℕ) := ((range (N+1-d)).filter fun j =>
    (fun i : Fin d => digit p z (j+i.val)) ∉ W).card
  have hb : ∀ᶠ N : ℕ in atTop, (F N : ℝ) / N ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hle : F N ≤ N := (card_filter_le _ _).trans (by rw [card_range]; omega)
    exact (div_le_one (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < N)).mpr
      (by exact_mod_cast hle)
  have he := eventually_lt_of_limsup_lt hz (isBoundedUnder_of_eventually_le hb)
  obtain ⟨b, h⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop b] with n hn
  have hv := (div_lt_iff₀ (by exact_mod_cast (show 0 < n+d by omega) : (0 : ℝ) < ↑(n+d))).mp
    (h (n+d) (by omega))
  rw [Nat.cast_add] at hv
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (range_mono (by omega))))) hv.le

theorem dilute_cost {p d k L m : ℕ} [Fact p.Prime] (hk : 0 < k) (hL : k ≤ L)
    {σ : ℕ → ℕ} (hpos : ∀ n i, i < k*(2*n+1) → σ (k*n^2 + i) = L*n^2 + i)
    (hgap : ∀ n j, L*n^2 + k*(2*n+1) ≤ j → j < L*(n+1)^2 → j ∉ Set.range σ)
    (hd : 1 ≤ d) {W : Set (Fin d → Fin p)} (hw : (fun _ => 0) ∈ W)
    {x z : PadicInt p} (hx : ∀ j, j ∉ Set.range σ → digit p x j = 0)
    (hz : ∀ i, digit p z i = digit p ((m : PadicInt p) * x) (σ i))
    {V δ : ℝ} (hv : upperCost p W z < V) (hv0 : 0 ≤ V) (hδ : (k : ℝ)*V < L*δ) :
    upperCost p W ((m : PadicInt p)*x) ≤ δ := by
  have hl := hk.trans_le hL
  have hδ0 : 0 < δ := pos_of_mul_pos_right ((mul_nonneg (Nat.cast_nonneg _) hv0).trans_lt hδ)
    (Nat.cast_nonneg _)
  obtain ⟨a, ha⟩ := eventually_atTop.1 (full_prefix_bound hd hv)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (absorb_linear (by positivity)
    (by positivity : 0 ≤ 3 * (↑(m+d) : ℝ)) (by positivity : 0 ≤ V*d) hδ)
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
  have h1 := zero_word_count hL hpos hgap hw hx hz (n+1)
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
