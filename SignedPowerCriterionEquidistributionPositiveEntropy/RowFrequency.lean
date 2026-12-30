/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.GoodPrefix

/-!
# Frequency of the improvement in the cost estimate

For one row, average the conditional probabilities of high entropy
over its roles. Counting the samples on which this average reaches
the threshold gives the row estimate underlying (13).
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Fintype Ω] {w : Ω → ℝ}

/-- Conditional probability of a high-entropy prefix at j+k, given the first j digits. -/
def goodChance (w : Ω → ℝ) (x : Ω → PadicInt p) (ε : ℝ) (k L j : ℕ) (i : Ω) : ℝ :=
  ∑ t, givenLabel w (fun s => PadicInt.toZModPow j (x s)) (PadicInt.toZModPow j (x i)) t *
    goodPrefix w x ε L (j+k) t

theorem given_mean {α : Type} [Fintype α] (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (u : Ω → ℝ) :
    ∑ i, w i * (∑ t, givenLabel w f (f i) t * u t) = ∑ i, w i * u i := by
  rw [← mass_transfer w f (fun a => ∑ t, givenLabel w f a t * u t)]
  simp_rw [mul_sum, ← mul_assoc, mass_given hw]
  rw [sum_comm]
  simp [ite_mul]

theorem good_chance_le (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (ε : ℝ) (k L j : ℕ) (i : Ω) : goodChance w x ε k L j i ≤ 1 := by
  unfold goodChance
  refine (sum_le_sum (fun t _ => mul_le_of_le_one_right (given_nonneg hw _ _ t) ?_)).trans_eq
    (given_sum hs _ _)
  unfold goodPrefix
  dsimp only
  split <;> norm_num

theorem chance_sum (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) {ε : ℝ} (hε : 0 ≤ ε) {L : ℕ} (hL : 0 < L)
    (k A M N : ℕ) (h : A+M+k+L ≤ N) :
    labelEntropy p w (fun i => PadicInt.toZModPow N (x i)) - (N - (M : ℝ)) - M * ε ≤
      ∑ j ∈ range M, ∑ i, w i * goodChance w x ε k L (A+j) i := by
  have hh := summed_gain hw hs x hε hL (A+k) M N (by omega)
  refine hh.trans_eq (sum_congr rfl fun j _ => ?_)
  rw [show A+k+j = A+j+k by omega]
  exact (given_mean hw (fun i => PadicInt.toZModPow (A+j) (x i))
    (goodPrefix w x ε L (A+j+k))).symm

theorem row_frequency (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) {ε : ℝ} (hε : 0 ≤ ε) {L r : ℕ} (hL : 0 < L) (hr : 0 < r)
    (k M N : ℕ) (A : Fin r → ℕ) (h : ∀ l, A l + M + k + L ≤ N) :
    labelEntropy p w (fun i => PadicInt.toZModPow N (x i)) - (N - (M : ℝ)) - 2*M*ε ≤
      ∑ j ∈ range M, ∑ i, w i * (if (r : ℝ)*ε ≤
        ∑ l, goodChance w x ε k L (A l+j) i then 1 else 0) := by
  let H := labelEntropy p w (fun i => PadicInt.toZModPow N (x i))
  let g := fun l j i => goodChance w x ε k L (A l+j) i
  let B := fun j i => if (r : ℝ)*ε ≤ ∑ l, g l j i then (1 : ℝ) else 0
  have he (j i) : ∑ l, g l j i ≤ (r : ℝ)*(ε+B j i) := by
    unfold B
    split
    · have ht := sum_le_sum (s := univ) (fun l _ => good_chance_le hw hs x ε k L (A l+j) i)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
      exact ht.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hε])
    · next hn => simpa using (not_le.mp hn).le
  have hi (j : ℕ) : (∑ l, ∑ i, w i * g l j i) ≤ (r : ℝ)*(ε + ∑ i, w i * B j i) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he j i) (hw i))).trans_eq ?_
    simp_rw [mul_left_comm (w _) (↑r : ℝ), ← mul_sum, mul_add (w _), sum_add_distrib,
      ← sum_mul, hs, one_mul]
  have htot : ∑ _ : Fin r, (H - (N - (M : ℝ)) - M*ε) ≤
      ∑ j ∈ range M, (r : ℝ)*(ε + ∑ i, w i * B j i) := by
    refine (sum_le_sum (s := univ) (fun l _ => chance_sum hw hs x hε hL k (A l) M N (h l))).trans ?_
    rw [sum_comm]
    exact sum_le_sum fun j _ => hi j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, sum_add_distrib,
    sum_const, card_range, nsmul_eq_mul] at htot
  have hh := le_of_mul_le_mul_left htot (by exact_mod_cast hr : (0 : ℝ) < r)
  change H - _ - _ ≤ ∑ j ∈ range M, ∑ i, w i * B j i
  linarith

end SignedPowerCriterionEquidistributionPositiveEntropy
