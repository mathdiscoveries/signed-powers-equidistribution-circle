/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Definitions

/-!
# From disjoint blocks to overlapping frequencies

Grouping starts by residue modulo the word length compares the cost
with a finite sum of averages to which the strong law applies.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset
variable {d : ℕ}

private theorem sum_blocks (f : ℕ → ℝ) (d k : ℕ) :
    (∑ i ∈ range (k*d), f i) = ∑ r ∈ range d, ∑ j ∈ range k, f (j*d + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [sum_range_succ (n := k), sum_add_distrib]

theorem overlapping_bound (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (hd : 0 < d) (U : ℝ)
    (h : ∀ r, Tendsto (fun k : ℕ => (∑ j ∈ range k, f (j*d + r)) / k) atTop (𝓝 U)) :
    limsup (fun n : ℕ => (∑ j ∈ range (n+1-d), f j) / n) atTop ≤ U := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : Tendsto (fun n : ℕ => n / d) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (k*d)] with n hn using (Nat.le_div_iff_mul_le hd).mpr hn
  have ht' : Tendsto (fun n : ℕ =>
      (∑ r ∈ range d, (∑ j ∈ range (n/d), f (j*d + r)) / ↑(n/d)) / d)
      atTop (𝓝 U) := by
    have he := (tendsto_finsetSum (range d) (fun r _ => (h r).comp ht)).div_const (d : ℝ)
    simpa [Function.comp_def, mul_div_cancel_left₀ _ hd'.ne'] using he
  apply le_of_forall_gt
  intro a ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  apply lt_of_le_of_lt _ hba
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_le _ (x := (0 : ℝ))
    intro n
    exact div_nonneg (sum_nonneg fun i _ => hf i) (by positivity)
  filter_upwards [ht'.eventually (gt_mem_nhds hb), eventually_ge_atTop d] with n hn hnd
  apply le_trans _ hn.le
  rw [← sum_div, ← sum_blocks, ← div_mul_eq_div_div]
  have h1 := Nat.mod_lt n hd
  have h2 := Nat.mod_add_div n d
  rw [mul_comm d] at h2
  have h3 : 0 < n / d := Nat.div_pos hnd hd
  exact div_le_div₀ (sum_nonneg fun i _ => hf i)
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hf i))
    (by positivity) (by exact_mod_cast (show n / d * d ≤ n by omega))

end SignedPowerCriterionEquidistributionPositiveEntropy
