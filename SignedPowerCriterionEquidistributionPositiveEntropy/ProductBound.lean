/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.ProductRole

/-!
# Product resampling bound

For fixed prime, row length and positive window size, a sufficiently
large number of separated rows gives arbitrarily small total error
relative to the product of the prefix length and the row count.
The input may have any probability law on a finite sample space.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

theorem product_bound (p : ℕ) [Fact p.Prime] {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧
    ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] (w : Ω → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    ∀ (x : Ω → PadicInt p) (e : Fin K → Fin r → ℕ),
    (∀ i a b, a < b → e i b + q ≤ e i a) →
    (∀ i i', i ≠ i' → ∀ a b c d, a < b → c < d →
      e i a - e i b ≠ e i' c - e i' d) →
    ∀ E M N : ℕ, E+M+q ≤ N → (∀ i b, e i b ≤ E) →
    ∀ a : Fin K → Fin r → PadicInt p,
    (∀ i i' (b : Fin r), 0 < b.val → a i b = a i' b) →
    ∀ φ : Fin K → Fin r → ZMod (p^q) → ℂ, (∀ i b u, ‖φ i b u‖ ≤ 1) →
    (∑ i, ∑ v ∈ range M,
      ‖(∑ t, (w t : ℂ) * ∏ b, φ i b (window (E - e i b + v) q (a i b * x t))) -
        ∑ t, (w t : ℂ) * ∏ b, windowMean w x (E - e i b + v) q (a i b) (φ i b) (x t)‖)
      ≤ ε * (N * (K : ℝ)) := by
  let L := Real.logb p (Fintype.card (Fin r → ZMod (p^q)))
  have hδ : 0 < ε / r := div_pos hε (by exact_mod_cast hr)
  have hsml (l : Fin r) : ∀ᶠ K : ℕ in atTop, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      2 * Real.sqrt (Real.log p) *
        Real.sqrt (q * ρ * L + q / Real.sqrt ((K : ℝ) * ρ ^ (Ioi l).card)) < ε / r := by
    obtain ⟨ρ,hρ,hρ',hb⟩ := role_error_small q L p (Ioi l).card hδ
    filter_upwards [hb] with K h
    exact ⟨ρ,hρ,hρ',h⟩
  filter_upwards [eventually_all.mpr hsml, eventually_gt_atTop 0] with K hK hpos
  refine ⟨hpos, ?_⟩
  intro Ω _ _ w hw hs x e hg hd E M N hN he a ha φ hφ
  let R := fun (l : Fin r) (i : Fin K) (v : ℕ) =>
    let A := fun b => E - e i b + v
    ‖∑ t, (w t : ℂ) * (otherFactors w x A (a i) (φ i) l (x t) t *
        (φ i l (window (A l) q (a i l * x t)) -
          windowMean w x (A l) q (a i l) (φ i l) (x t)))‖
  calc
    _ ≤ ∑ i, ∑ v ∈ range M, ∑ l, R l i v := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro v _
      rw [← sum_sub_distrib]
      simp_rw [← mul_sub, hybrid_difference, mul_sum]
      rw [sum_comm]
      exact norm_sum_le _ _
    _ = ∑ l, ∑ i, ∑ v ∈ range M, R l i v := by
      simp_rw [sum_comm (s := range M) (t := (univ : Finset (Fin r)))]
      rw [sum_comm]
    _ ≤ ∑ _l : Fin r, ε / r * (N * (K : ℝ)) := by
      apply sum_le_sum
      intro l _
      obtain ⟨ρ,hρ,hρ',h⟩ := hK l
      exact (product_role hw hs x hρ hρ'.le hpos e l hq hg hd E M hN he a
        (fun i b hbl => ha i _ b (by omega)) φ hφ).trans
        (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h.le (by positivity))
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_div_cancel₀ _ (by exact_mod_cast hr.ne' : (r : ℝ) ≠ 0)]

end SignedPowerCriterionEquidistributionPositiveEntropy
