/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Cost
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Short closed walks

A lower bound for mean vertex cost on short closed walks holds at every
length. Splitting at a repeated vertex preserves both length and total cost.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {α : Type} [Fintype α]

omit [Fintype α] in
private theorem splice_sum (f : α → ℝ) (v : ℕ → α) (i g k : ℕ) :
    (∑ j ∈ Finset.range (i + g + k), f (v j)) =
    (∑ j ∈ Finset.range g, f (v (i + j))) +
    (∑ j ∈ Finset.range (i + k), f (if j < i then v j else v (j + g))) := by
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h₁ : (∑ j ∈ Finset.range i, f (if j < i then v j else v (j+g))) =
      ∑ j ∈ Finset.range i, f (v j) := Finset.sum_congr rfl fun j hj => by
    rw [ite_eq_left (Finset.mem_range.mp hj)]
  have h₂ : (∑ j ∈ Finset.range k, f (if i+j < i then v (i+j) else v (i+j+g))) =
      ∑ j ∈ Finset.range k, f (v (i+g+j)) := Finset.sum_congr rfl fun j _ => by
    rw [ite_eq_right (by omega), show i+j+g = i+g+j by omega]
  rw [h₁, h₂]
  ring

/-- Reduction to lengths no greater than the size of the state space. -/
theorem short_walk_bound (R : α → α → Prop) (f : α → ℝ) (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n ≤ Fintype.card α → ∀ v : ℕ → α,
      v n = v 0 → (∀ j < n, R (v j) (v (j+1))) →
      c * n ≤ ∑ j ∈ Finset.range n, f (v j))
    (n : ℕ) (hn : 0 < n) (v : ℕ → α)
    (hv : v n = v 0) (hr : ∀ j < n, R (v j) (v (j+1))) :
    c * n ≤ ∑ j ∈ Finset.range n, f (v j) := by
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hsmall : n ≤ Fintype.card α
    · exact h n hn hsmall v hv hr
    obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin n => v i.val)
      (by simpa using lt_of_not_ge hsmall)
    obtain ⟨i,j,hij,hj,hvij⟩ : ∃ i j, i < j ∧ j < n ∧ v i = v j := by
      rcases lt_or_gt_of_ne hab with hab' | hab'
      · exact ⟨a,b,hab',b.isLt,he⟩
      · exact ⟨b,a,hab',a.isLt,he.symm⟩
    let g := j - i
    let k := n - j
    have hj' : i + g = j := by unfold g; omega
    have hn' : i + g + k = n := by unfold k; omega
    have hg : 0 < g := by omega
    have h₁ := ih g (by omega) hg (fun r => v (i+r)) (by simp only [hj', add_zero, hvij])
      (fun r hrg => by simpa only [← add_assoc] using hr (i+r) (by omega))
    let w (r : ℕ) := if r < i then v r else v (r+g)
    have hleft (r : ℕ) (hr : r ≤ i) : w r = v r := by
      unfold w
      split_ifs with hri
      · rfl
      · rw [show r = i by omega, hj', hvij]
    have hw : w (i+k) = w 0 := by
      rw [hleft 0 (by omega)]
      unfold w
      rw [ite_eq_right (by omega), show i+k+g = n by omega, hv]
    have hw' (r : ℕ) (hr' : r < i+k) : R (w r) (w (r+1)) := by
      by_cases hri : r < i
      · rw [hleft _ hri.le, hleft _ hri]
        exact hr r (by omega)
      · unfold w
        rw [ite_eq_right hri, ite_eq_right (by omega), show r+1+g = r+g+1 by omega]
        exact hr _ (by omega)
    have h₂ := ih (i+k) (by omega) (by omega) w hw hw'
    have hs := splice_sum f v i g k
    rw [hn'] at hs
    rw [hs, show (n:ℝ) = (g:ℝ) + ↑(i+k) by exact_mod_cast (show n = g + (i+k) by omega), mul_add]
    exact add_le_add h₁ h₂

end SignedPowerCriterionEquidistributionPositiveEntropy
