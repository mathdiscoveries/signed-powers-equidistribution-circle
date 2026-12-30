/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.ConditionalPhase
public import SignedPowerCriterionEquidistributionPositiveEntropy.Resampling

/-!
# Successive replacement of window factors

The product difference telescopes in increasing order of the roles.
At a fixed role, earlier conditional means use only the available prefix.
The current factor is an affine function of the raw digit window followed
by the specified bounded test.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

theorem hybrid_difference {r : ℕ} (F G : Fin r → ℂ) :
    (∏ b, F b) - (∏ b, G b) =
      ∑ l, (∏ b ∈ univ.erase l, if b < l then G b else F b) * (F l - G l) := by
  let H := fun n : ℕ => ∏ b, if (b : Fin r).val < n then G b else F b
  have e (l : Fin r) : H l.val - H (l.val+1) =
      (∏ b ∈ univ.erase l, if b < l then G b else F b) * (F l - G l) := by
    unfold H
    rw [← prod_erase_mul _ _ (mem_univ l), ← prod_erase_mul univ
      (fun b : Fin r => if b.val < l.val+1 then G b else F b) (mem_univ l),
      ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), mul_sub]
    congr 1
    · congr 1
      apply prod_congr rfl
      intro b hb
      have hne := (mem_erase.mp hb).1
      split <;> split <;> first | rfl | omega
  simp_rw [← e]
  rw [Fin.sum_univ_eq_sum_range (fun n => H n - H (n+1)), sum_range_sub']
  simp [H]

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Fintype Ω] {w : Ω → ℝ}

/-- Conditional expectation of a test of a window of the product a*x,
at the residue of y just before that window. -/
def windowMean (w : Ω → ℝ) (x : Ω → PadicInt p) (j q : ℕ)
    (a : PadicInt p) (φ : ZMod (p^q) → ℂ) (y : PadicInt p) : ℂ :=
  ∑ t, (givenLabel w (fun s => PadicInt.toZModPow j (x s))
    (PadicInt.toZModPow j y) t : ℂ) * φ (window j q (a * x t))

theorem windowMean_norm (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (j q : ℕ) (a : PadicInt p)
    (φ : ZMod (p^q) → ℂ) (hφ : ∀ u, ‖φ u‖ ≤ 1) (y : PadicInt p) :
    ‖windowMean w x j q a φ y‖ ≤ 1 :=
  mean_norm_le (given_nonneg hw _ _) (given_sum hs _ _) _ (fun _ => hφ _)

theorem windowMean_cast (w : Ω → ℝ) (x : Ω → PadicInt p) {j n : ℕ} (hj : j ≤ n)
    (q : ℕ) (a : PadicInt p) (φ : ZMod (p^q) → ℂ) (y : PadicInt p) :
    windowMean w x j q a φ (PadicInt.toZModPow n y).val = windowMean w x j q a φ y := by
  have he : PadicInt.toZModPow j ((PadicInt.toZModPow n y).val : PadicInt p) =
      PadicInt.toZModPow j y := by
    rw [map_natCast, ← PadicInt.cast_toZModPow j n hj y, ZMod.cast_eq_val]
  simp only [windowMean, he]

theorem windowMean_affine (hw : ∀ i, 0 ≤ w i) (x : Ω → PadicInt p) (j q : ℕ)
    (a : PadicInt p) (φ : ZMod (p^q) → ℂ) (s : Ω) :
    let f := fun i => PadicInt.toZModPow j (x i)
    ∑ u, (labelMass (givenLabel w f (f s)) (fun t => window j q (x t)) u : ℂ) *
      φ (window j q (a * ((f s).val : PadicInt p)) + PadicInt.toZModPow q a * u) * (w s : ℂ) =
        windowMean w x j q a φ (x s) * w s := by
  intro f
  rw [← sum_mul, complex_transfer _ _ (fun u =>
    φ (window j q (a * ((f s).val : PadicInt p)) + PadicInt.toZModPow q a * u))]
  by_cases hz : w s = 0
  · simp [hz]
  have hm := ne_of_gt (lt_of_lt_of_le ((hw s).lt_of_ne (Ne.symm hz)) (mass_ge hw f s))
  apply congrArg (· * (w s : ℂ))
  apply sum_congr rfl
  intro t _
  change (givenLabel w f (f s) t : ℂ) * _ = (givenLabel w f (f s) t : ℂ) * _
  by_cases he : f t = f s
  · rw [window_mul j q a (x t), show PadicInt.toZModPow j (x t) = f s from he]
  simp [givenLabel, hm, he]

variable {r q : ℕ}

/-- The factors other than the role being replaced, evaluated with a
candidate prefix y and the original future sample t. -/
def otherFactors (w : Ω → ℝ) (x : Ω → PadicInt p) (A : Fin r → ℕ)
    (a : Fin r → PadicInt p) (φ : Fin r → ZMod (p^q) → ℂ)
    (l : Fin r) (y : PadicInt p) (t : Ω) : ℂ :=
  ∏ b ∈ univ.erase l, if b < l then windowMean w x (A b) q (a b) (φ b) y
    else φ b (window (A b) q (a b * x t))

theorem otherFactors_norm (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (A : Fin r → ℕ) (a : Fin r → PadicInt p)
    (φ : Fin r → ZMod (p^q) → ℂ) (hφ : ∀ b u, ‖φ b u‖ ≤ 1)
    (l : Fin r) (y : PadicInt p) (t : Ω) :
    ‖otherFactors w x A a φ l y t‖ ≤ 1 := by
  unfold otherFactors
  rw [norm_prod]
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro b _
  split
  · exact windowMean_norm hw hs _ _ _ _ _ (hφ b) _
  · exact hφ _ _

theorem otherFactors_cast (w : Ω → ℝ) (x : Ω → PadicInt p) (A : Fin r → ℕ)
    (a : Fin r → PadicInt p) (φ : Fin r → ZMod (p^q) → ℂ) (l : Fin r)
    {j : ℕ} (hj : ∀ b, b < l → A b ≤ j) (t : Ω) :
    otherFactors w x A a φ l (PadicInt.toZModPow j (x t)).val t =
      otherFactors w x A a φ l (x t) t := by
  apply prod_congr rfl
  intro b _
  split
  · exact windowMean_cast _ _ (hj b ‹_›) _ _ _ _
  · rfl

theorem hybrid_step (hw : ∀ i, 0 ≤ w i) (x : Ω → PadicInt p) (A : Fin r → ℕ)
    (a : Fin r → PadicInt p) (φ : Fin r → ZMod (p^q) → ℂ) (l : Fin r)
    {j : ℕ} (he : A l = j) (hj : ∀ b, b < l → A b ≤ j) :
    let f := fun i => PadicInt.toZModPow j (x i)
    let g := fun i => window j q (x i)
    let F := fun (z : ZMod (p^j)) (u : ZMod (p^q)) (t : Ω) =>
      otherFactors w x A a φ l z.val t *
        φ l (window j q (a l * (z.val : PadicInt p)) + PadicInt.toZModPow q (a l) * u)
    (∑ t, (w t : ℂ) * F (f t) (g t) t) -
        (∑ t, (w t : ℂ) * ∑ u, (labelMass (givenLabel w f (f t)) g u : ℂ) * F (f t) u t) =
      ∑ t, (w t : ℂ) * (otherFactors w x A a φ l (x t) t *
        (φ l (window (A l) q (a l * x t)) - windowMean w x (A l) q (a l) (φ l) (x t))) := by
  intro f g F
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  dsimp only [F, f, g]
  rw [he, otherFactors_cast w x A a φ l hj, ← window_mul j q (a l) (x t)]
  have hb := windowMean_affine hw x j q (a l) (φ l) t
  dsimp only at hb
  rw [← sum_mul] at hb
  simp_rw [mul_left_comm (↑(labelMass _ _ _) : ℂ) (otherFactors _ _ _ _ _ _ _ _), ← mul_sum]
  linear_combination -otherFactors w x A a φ l (x t) t * hb

end SignedPowerCriterionEquidistributionPositiveEntropy
