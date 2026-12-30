/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Minorant
public import SignedPowerCriterionEquidistributionPositiveEntropy.Cover
public import SignedPowerCriterionEquidistributionPositiveEntropy.Run

/-!
# Averaging complete words across consecutive windows

At each internal offset the starts in the translated windows form a subset of the
starts in the full prefix. Averaging over offsets gives the counting step of §5.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset
variable {p d T N M A : ℕ} [hp : Fact p.Prime]

theorem window_digit (y : PadicInt p) (j i : ℕ) (hi : i < T) :
    digit p (window j T y).val i = digit p y (j+i) := by
  obtain ⟨z, hz, hw⟩ := window_split j T y
  rw [hw, digit_congr (x := ((PadicInt.toZModPow T z).val : PadicInt p))
    (y := z) (n := T) (by simp) i hi]
  exact (congrArg (fun x => digit p x (j+i)) hz |>.trans
    (suffix_digit j i _ (ZMod.val_lt _) z)).symm

theorem window_count (W : Set (Fin d → Fin p)) (hT : d ≤ T)
    (hA : A+M+T ≤ N) (hn : 0 < N) (y : PadicInt p) :
    ∑ v ∈ range M, cellCost W T (window (A+v) T y) ≤ N * prefixCost W N y := by
  have hh : (0 : ℝ) < ↑(T+1-d : ℕ) := by exact_mod_cast (show 0 < T+1-d by omega)
  let f (j : ℕ) : ℝ := if (fun i : Fin d => digit p y (j+i.val)) ∉ W then 1 else 0
  have hsum : (N : ℝ) * prefixCost W N y = ∑ j ∈ range (N+1-d), f j := by
    unfold prefixCost
    rw [mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]
    unfold f
    rw [← sum_filter]
    simp
  unfold cellCost
  rw [hsum, ← sum_div, sum_comm, div_le_iff₀ hh, mul_comm]
  refine le_trans (sum_le_sum (g := fun _ => ∑ j ∈ range (N+1-d), f j) ?_) (by simp)
  intro j hj
  simp only [mem_range] at hj
  let a (v : ℕ) := A+v+j
  have sub : (range M).image a ⊆ range (N+1-d) := by
    intro b hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    simp only [mem_range, a] at *
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) sub
    (fun i _ _ => by unfold f; split <;> norm_num))
  rw [sum_image (by intro i _ l _ h; unfold a at h; omega : Set.InjOn a ↑(range M))]
  apply le_of_eq
  apply sum_congr rfl
  intro v _
  have e : (fun i : Fin d => digit p (window (A+v) T y).val (j+i.val)) =
      (fun i : Fin d => digit p y (a v+i.val)) := by
    funext i
    rw [window_digit _ _ _ (by omega), ← Nat.add_assoc]
  simp only [e, f]
end SignedPowerCriterionEquidistributionPositiveEntropy
