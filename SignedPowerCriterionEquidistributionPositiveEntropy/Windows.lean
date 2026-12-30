/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Schedule
public import SignedPowerCriterionEquidistributionPositiveEntropy.Gaps

/-!
# Window counts on the quadratic schedule

Within each pair of runs compare the actual cost with the cost on
the extracted free digits and charge the boundaries to a fixed
allowance per pair.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

theorem end_loss (u v : ℕ → ℝ) (n C : ℕ) (hu : ∀ i, u i ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, i+C ≤ n → u i ≤ v i) :
    ∑ i ∈ range n, u i ≤ (∑ i ∈ range n, v i) + C := by
  have he : n = n-C + min n C := by omega
  calc
    _ = (∑ i ∈ range (n-C), u i) + ∑ i ∈ range (min n C), u (n-C+i) := by
      rw [← sum_range_add, ← he]
    _ ≤ _ := by
      refine add_le_add ?_ ?_
      · exact (sum_le_sum fun i hi => hc i (by simp at hi; omega)).trans
          (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun i _ _ => hv i))
      · exact (sum_le_sum fun i (_ : i ∈ range (min n C)) => hu (n-C+i)).trans
          (by simp)

theorem start_end_loss (u : ℕ → ℝ) (n C : ℕ) (hu : ∀ i, u i ≤ 1)
    (hc : ∀ i, C ≤ i → i+C ≤ n → u i = 0) :
    ∑ i ∈ range n, u i ≤ (C : ℝ) + C := by
  apply (end_loss u (fun i => if i < C then 1 else 0) n C hu
    (fun _ => by split <;> simp) (by
      intro i hi
      split
      · exact hu i
      · rw [hc i (by omega) hi])).trans
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine add_le_add_left ?_ _
  have hs : (range n).filter (fun i => i < C) ⊆ range C :=
    fun i hi => mem_range.mpr (mem_filter.mp hi).2
  exact_mod_cast (card_le_card hs).trans_eq (card_range _)

theorem quadratic_count {k L C : ℕ} (hL : k ≤ L) (u v : ℕ → ℝ)
    (hu : ∀ i, u i ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hf : ∀ n i, i+C ≤ k*(2*n+1) → u (L*n^2 + i) = v (k*n^2 + i))
    (hz : ∀ n j, L*n^2 + k*(2*n+1) + C ≤ j → j+C ≤ L*(n+1)^2 → u j = 0)
    (n : ℕ) :
    ∑ i ∈ range (L*n^2), u i ≤ (∑ i ∈ range (k*n^2), v i) + n * (3 * (C : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he (a : ℕ) : a*(n+1)^2 = a*n^2 + a*(2*n+1) := by ring
    have hcut : L*(2*n+1) = k*(2*n+1) + (L-k)*(2*n+1) := by
      rw [← add_mul, Nat.add_sub_of_le hL]
    have h1 := end_loss (fun i => u (L*n^2+i)) (fun i => v (k*n^2+i)) (k*(2*n+1)) C
      (fun _ => hu _) (fun _ => hv _) (fun i hi => (hf n i hi).le)
    have h2 := start_end_loss (fun i => u (L*n^2 + (k*(2*n+1)+i))) ((L-k)*(2*n+1)) C
      (fun _ => hu _) (fun i hi hi' => hz n _ (by omega) (by rw [he L, hcut]; omega))
    rw [he L, he k, sum_range_add, sum_range_add v, hcut, sum_range_add
      (fun i => u (L*n^2 + i)), Nat.cast_add, Nat.cast_one]
    linarith

theorem zero_word_count {p k L m d : ℕ} [Fact p.Prime] {σ : ℕ → ℕ}
    (hL : k ≤ L)
    (hpos : ∀ n i, i < k*(2*n+1) → σ (k*n^2 + i) = L*n^2 + i)
    (hgap : ∀ n j, L*n^2 + k*(2*n+1) ≤ j → j < L*(n+1)^2 → j ∉ Set.range σ)
    {W : Set (Fin d → Fin p)} (hw : (fun _ => 0) ∈ W)
    {x z : PadicInt p} (hx : ∀ j, j ∉ Set.range σ → digit p x j = 0)
    (hz : ∀ i, digit p z i = digit p ((m : PadicInt p) * x) (σ i)) (n : ℕ) :
    (∑ j ∈ range (L*n^2), if (fun i : Fin d => digit p ((m : PadicInt p)*x) (j+i.val)) ∉ W
        then (1 : ℝ) else 0) ≤
      (∑ j ∈ range (k*n^2), if (fun i : Fin d => digit p z (j+i.val)) ∉ W
        then (1 : ℝ) else 0) + n * (3 * (↑(m+d) : ℝ)) := by
  refine quadratic_count hL _ _ (fun _ => by split <;> simp) (fun _ => by split <;> simp) ?_ ?_ n
  · intro t j hj
    have he : (fun i : Fin d => digit p ((m : PadicInt p)*x) (L*t^2+j+i.val)) =
        (fun i : Fin d => digit p z (k*t^2+j+i.val)) := by
      funext i
      rw [hz, add_assoc, add_assoc, hpos t (j+i.val) (by omega)]
    rw [he]
  · intro t j hj hj'
    have he : (fun i : Fin d => digit p ((m : PadicInt p)*x) (j+i.val)) = fun _ => 0 := by
      funext i
      exact zero_run x m _ (fun r h1 h2 => hx r (hgap t r h1 h2)) (by omega) (by omega)
    simp [he, hw]

end SignedPowerCriterionEquidistributionPositiveEntropy
