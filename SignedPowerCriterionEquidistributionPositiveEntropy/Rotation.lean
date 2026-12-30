/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Cost
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# A strict gap between the periodic and uniform costs

Rotate all words of length d through every starting position. The average
for a fixed position is uniform. If the zero word is forbidden its orbit
has cost one, so some other orbit must have cost below the average.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology Fin.NatCast


variable {p d : ℕ} [NeZero p] {W : Set (Fin d → Fin p)}

omit [NeZero p] in
private theorem sum_bad (W : Set (Fin d → Fin p)) :
    (∑ w : Fin d → Fin p, if w ∉ W then (1 : ℝ) else 0) = (Wᶜ.ncard : ℝ) := by
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card' ]
  congr 2
  ext
  simp

omit [NeZero p] in
private theorem sum_rotated [NeZero d] (W : Set (Fin d → Fin p)) (j : ℕ) :
    (∑ w : Fin d → Fin p, if (fun i : Fin d => w (↑j + i)) ∉ W then (1 : ℝ) else 0) =
      (Wᶜ.ncard : ℝ) := by
  rw [← sum_bad]
  let e := Equiv.arrowCongr (Equiv.addLeft (j : Fin d)).symm (Equiv.refl (Fin p))
  exact Equiv.sum_comp e (fun w => if w ∉ W then (1 : ℝ) else 0)

omit [NeZero p] in
private theorem rotate_le (n : ℕ) (W : Set (Fin (n+1) → Fin p))
    (w : Fin (n+1) → Fin p) :
    minCycleCost p W * (↑(n + 1) : ℝ) ≤
      ∑ j ∈ Finset.range (n+1),
        if (fun i : Fin (n+1) => w (↑j + i)) ∉ W then (1 : ℝ) else 0 := by
  have h := (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mp
    (cycle_le W n (fun k => w (k : Fin (n+1))))
  rw [Finset.natCast_card_filter] at h
  have cast_mod (a : ℕ) : ((↑(a % (n+1))) : Fin (n+1)) = ↑a := by
    ext
    simp
  simpa only [cast_mod, Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self] using h

theorem cycle_lt_uniform (hd : 1 ≤ d) (hW : W.Nonempty) (hW' : W ≠ Set.univ) :
    minCycleCost p W < uniformCost p W := by
  by_cases hz : (fun _ => 0) ∈ W
  · rw [cycle_zero hz]
    exact uniformCost_pos hW'
  obtain _ | n := d
  · omega
  let f := fun (w : Fin (n+1) → Fin p) (j : ℕ) =>
    if (fun i : Fin (n+1) => w (↑j + i)) ∉ W then (1 : ℝ) else 0
  have hu := uniformCost_lt_one hW
  have hd' : (0 : ℝ) < ↑(n + 1) := by positivity
  by_contra! he
  have hlt : (∑ _w : Fin (n+1) → Fin p, uniformCost p W * (↑(n + 1) : ℝ)) <
      ∑ w : Fin (n+1) → Fin p, ∑ j ∈ Finset.range (n+1), f w j := by
    apply Finset.sum_lt_sum
    · intro w _
      exact (mul_le_mul_of_nonneg_right he hd'.le).trans (rotate_le n W w)
    · refine ⟨fun _ => 0, Finset.mem_univ _, ?_⟩
      simpa [f, hz] using mul_lt_mul_of_pos_right hu hd'
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (n+1))] at hlt
  have hall (j : ℕ) : (∑ w : Fin (n+1) → Fin p, f w j) = (Wᶜ.ncard : ℝ) :=
    sum_rotated W j
  simp only [hall, Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hlt
  have hc : (Wᶜ.ncard : ℝ) + W.ncard = (p : ℝ) ^ (n+1) := by
    exact_mod_cast (show Wᶜ.ncard + W.ncard = p ^ (n+1) by
      rw [Set.ncard_compl_add_ncard, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin])
  have hp : 0 < p := NeZero.pos p
  have hx : (p : ℝ) ^ (n+1) * uniformCost p W = Wᶜ.ncard := by
    unfold uniformCost
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]
    linarith
  rw [← mul_assoc, hx, mul_comm] at hlt
  exact lt_irrefl _ hlt

end SignedPowerCriterionEquidistributionPositiveEntropy
