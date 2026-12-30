/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Chain
public import SignedPowerCriterionEquidistributionPositiveEntropy.Modular

/-!
# Conditional information for p-adic windows

A prefix of length j+q has exactly the information of the prefix
of length j and the window of length q starting there. Use this
partition identity in the sliding entropy calculation.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {p : ℕ} [hp : Fact p.Prime] {Ω α β : Type} [Fintype Ω]

theorem prefix_window_eq (j q : ℕ) (x y : PadicInt p) :
    PadicInt.toZModPow (j+q) x = PadicInt.toZModPow (j+q) y ↔
    (PadicInt.toZModPow j x, window j q x) = (PadicInt.toZModPow j y, window j q y) := by
  constructor
  · intro h
    rw [← PadicInt.cast_toZModPow j (j+q) (Nat.le_add_right _ _) x,
      ← PadicInt.cast_toZModPow j (j+q) (Nat.le_add_right _ _) y]
    simp [window, h]
  · intro h
    have he (x : PadicInt p) : (PadicInt.toZModPow (j+q) x).val =
        (PadicInt.toZModPow j x).val + p^j * (window j q x).val := by
      rw [window, ZMod.val_natCast, Nat.mod_eq_of_lt, split_residue]
      exact (Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos _)).mpr
        (by rw [mul_comm, ← pow_add]; exact ZMod.val_lt _)
    apply ZMod.val_injective
    rw [he x, he y, (Prod.mk.inj h).1, (Prod.mk.inj h).2]

/-- Decrease of the conditional entropy of a finite observation when
the first j input digits are extended by q digits. -/
def windowInfo (w : Ω → ℝ) (x : Ω → PadicInt p) (j q : ℕ) (u : Ω → α) : ℝ :=
  let r := fun n => labelEntropy p w (fun i => (PadicInt.toZModPow n (x i), u i)) -
      labelEntropy p w (fun i => PadicInt.toZModPow n (x i))
  r j - r (j+q)

variable {w : Ω → ℝ} [Fintype α] [Fintype β]

omit [Fintype α] in
theorem window_info_eq (w : Ω → ℝ) (x : Ω → PadicInt p) (j q : ℕ) (u : Ω → α) :
    let f := fun i => PadicInt.toZModPow j (x i)
    let g := fun i => window j q (x i)
    windowInfo w x j q u =
      (labelEntropy p w (fun i => (f i,g i)) - labelEntropy p w f) -
      (labelEntropy p w (fun i => ((f i,u i),g i)) - labelEntropy p w (fun i => (f i,u i))) := by
  intro f g
  rw [← exchange_drop, windowInfo]
  dsimp only
  rw [entropy_congr _ w (f := fun i => (PadicInt.toZModPow (j+q) (x i), u i))
    (g := fun i => ((f i,g i),u i)) (fun i k => by simp [prefix_window_eq j q, f, g]),
    entropy_congr _ w (f := fun i => PadicInt.toZModPow (j+q) (x i))
      (g := fun i => (f i,g i)) (fun i k => prefix_window_eq j q _ _)]

theorem window_info_mono (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (j q : ℕ) (u : Ω → α) (v : Ω → β)
    (h : ∀ i k, v i = v k → u i = u k) :
    windowInfo w x j q u ≤ windowInfo w x j q v := by
  rw [window_info_eq, window_info_eq]
  apply sub_le_sub_left
  exact entropy_refine (by exact_mod_cast hp.out.one_lt) hw hs _ _ _
    (fun i k he => by rw [(Prod.mk.inj he).1, h i k (Prod.mk.inj he).2])

theorem window_info_bounds (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (j q : ℕ) (u : Ω → α) :
    windowInfo w x j q u ∈ Set.Icc 0 (q : ℝ) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [window_info_eq]
  constructor
  · exact sub_nonneg.mpr (entropy_refine hp' hw hs _ _ _ (fun _ _ h => congrArg Prod.fst h))
  · refine (sub_le_self _ (sub_nonneg.mpr (entropy_extend hp' hw hs _ _))).trans
      ((entropy_conditioning hp' hw hs _ _).trans ?_)
    rw [label_entropy_eq]
    refine (entropy_range_bound hp' _ (mass_nonneg hw _) (mass_sum hs _)).trans ?_
    rw [ZMod.card, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hp', mul_one]

theorem window_info_sum (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (n q : ℕ) (u : Ω → α)
    (Q m : ℕ) (hc : Fintype.card α ≤ Q^m) :
    ∑ j : Fin n, windowInfo w x j.val q u ≤ q * (m : ℝ) * Real.logb p Q := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [Fin.sum_univ_eq_sum_range (fun j => windowInfo w x j q u)]
  let H := fun j => labelEntropy p w (fun i => (PadicInt.toZModPow j (x i), u i)) -
      labelEntropy p w (fun i => PadicInt.toZModPow j (x i))
  exact sliding_entropy hp' _ (mass_nonneg hw u) (mass_sum hs u) Q m hc H n q
    (fun _ _ => (entropy_conditioning hp' hw hs _ _).trans_eq (label_entropy_eq _ _ _))
    (fun _ _ => sub_nonneg.mpr (entropy_extend hp' hw hs _ _))

end SignedPowerCriterionEquidistributionPositiveEntropy
