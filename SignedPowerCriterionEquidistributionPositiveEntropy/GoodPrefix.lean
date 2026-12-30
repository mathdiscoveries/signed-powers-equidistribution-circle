/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Spread
public import SignedPowerCriterionEquidistributionPositiveEntropy.WindowInfo

/-!
# Entropy on high-entropy prefixes

Sum the deficit of the block entropy from its maximal value. The
overlapping windows charge the total deficit at most once per offset,
which accounts for incomplete end ranges without a digit-by-digit
multiplicity argument.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Fintype Ω] {w : Ω → ℝ}

theorem entropy_ceiling {α : Type} [Fintype α] (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (f : Ω → α) (n : ℕ) (hc : Fintype.card α = p^n) :
    labelEntropy p w f ≤ n := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [label_entropy_eq]
  refine (entropy_range_bound hp' _ (mass_nonneg hw _) (mass_sum hs _)).trans ?_
  rw [hc, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hp', mul_one]

theorem prefix_gain (hw : ∀ i, 0 ≤ w i) (x : Ω → PadicInt p) (j L : ℕ) :
    let f := fun i => PadicInt.toZModPow j (x i)
    let g := fun i => window j L (x i)
    labelEntropy p w (fun i => PadicInt.toZModPow (j+L) (x i)) - labelEntropy p w f =
    ∑ i, w i * labelEntropy p (givenLabel w f (f i)) g := by
  intro f g
  rw [entropy_congr _ w (f := fun i => PadicInt.toZModPow (j+L) (x i))
      (g := fun i => (f i,g i)) (fun i k => prefix_window_eq j L _ _),
    entropy_chain _ hw, mass_transfer w f (fun a => labelEntropy p (givenLabel w f a) g)]

theorem gain_le_length (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (j n : ℕ) (hj : j ≤ n) :
    labelEntropy p w (fun i => PadicInt.toZModPow n (x i)) -
      labelEntropy p w (fun i => PadicInt.toZModPow j (x i)) ≤ (n : ℝ) - j := by
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [prefix_gain hw, Nat.cast_add, add_sub_cancel_left]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (entropy_ceiling (p := p) (given_nonneg hw _ _) (given_sum hs _ _) _ L
      (ZMod.card _)) (hw i))).trans ?_
  rw [← sum_mul, hs, one_mul]

/-- Indicator of the event in (12), evaluated at an actual sample prefix. -/
def goodPrefix (w : Ω → ℝ) (x : Ω → PadicInt p) (ε : ℝ) (L s : ℕ) (i : Ω) : ℝ :=
  let f := fun t => PadicInt.toZModPow s (x t)
  if ε*L ≤ labelEntropy p (givenLabel w f (f i)) (fun t => window s L (x t)) then 1 else 0

theorem good_prefix_gain (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) {ε : ℝ} (hε : 0 ≤ ε) (L j : ℕ) :
    labelEntropy p w (fun i => PadicInt.toZModPow (j+L) (x i)) -
      labelEntropy p w (fun i => PadicInt.toZModPow j (x i)) ≤
    (ε + ∑ i, w i * goodPrefix w x ε L j i) * L := by
  rw [prefix_gain hw]
  have he : (ε + ∑ i, w i * goodPrefix w x ε L j i) * L =
      ∑ i, w i * ((ε + goodPrefix w x ε L j i) * L) := by
    simp_rw [← mul_assoc, mul_add (w _), ← sum_mul, sum_add_distrib, ← sum_mul, hs, one_mul]
  rw [he]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  unfold goodPrefix
  dsimp only
  split
  · have h := entropy_ceiling (p := p)
      (given_nonneg hw (fun t => PadicInt.toZModPow j (x t)) (PadicInt.toZModPow j (x i)))
      (given_sum hs _ _) (fun t => window j L (x t)) L (ZMod.card _)
    linarith [mul_nonneg hε (Nat.cast_nonneg (α := ℝ) L)]
  · next h => simpa using (not_le.mp h).le

theorem summed_gain (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) {ε : ℝ} (hε : 0 ≤ ε) {L : ℕ} (hL : 0 < L)
    (A M N : ℕ) (h : A+M+L ≤ N) :
    labelEntropy p w (fun i => PadicInt.toZModPow N (x i)) - (N - (M : ℝ)) - M * ε ≤
      ∑ j ∈ range M, ∑ i, w i * goodPrefix w x ε L (A+j) i := by
  let H := fun n => labelEntropy p w (fun i => PadicInt.toZModPow n (x i))
  let D := fun j => H (A+j) - (A+j : ℕ) + (N - H N)
  have hd := sliding_drop D M L (B := (N : ℝ) - H N) (by
    intro i _
    have hh : H (A+i) ≤ (↑(A+i) : ℝ) := entropy_ceiling hw hs _ _ (ZMod.card _)
    unfold D
    linarith) (by
    intro i hi
    have hh := gain_le_length hw hs x (A+(M+i)) N (by omega)
    unfold D H
    linarith)
  let g := fun j => ∑ i, w i * goodPrefix w x ε L (A+j) i
  have he (j : ℕ) : (1 - ε - g j) * L ≤ D j - D (j+L) := by
    have hg := good_prefix_gain hw hs x hε L (A+j)
    unfold D H g
    rw [add_assoc A j L] at hg
    push_cast
    linarith
  have ht := (sum_le_sum (s := range M) (fun j _ => he j)).trans hd
  rw [← sum_mul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm (↑L : ℝ)] at ht
  have hu := le_of_mul_le_mul_right ht (by exact_mod_cast hL : (0 : ℝ) < L)
  unfold g H at hu
  linarith

end SignedPowerCriterionEquidistributionPositiveEntropy
