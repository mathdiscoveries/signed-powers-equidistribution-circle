/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Tower
public import SignedPowerCriterionEquidistributionPositiveEntropy.TailPhase
public import SignedPowerCriterionEquidistributionPositiveEntropy.Spread

/-!
# Conditional Fourier estimates

For a window of length k+L, first condition on the initial k digits as
well. Entropy of the final L digits then controls the modulus of the
conditional character mean. Averaging gives a bound in terms of the
probability of seeing a high-entropy prefix.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset Real

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Fintype Ω] {w : Ω → ℝ}

/-- Transfer the window character to final blocks on a fixed prefix fiber. -/
theorem fine_contraction (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (j k : ℕ) {L v : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε : ε ≤ 1) (hv : Real.logb p 2 + v ≤ ε*L/2)
    (h : ℤ) (hh : h ≠ 0) (hhv : padicValNat p h.natAbs ≤ v)
    (a : PadicInt p) (ha : IsUnit a) (r : ZMod (p^(j+k)))
    (hr : ∀ i, w i ≠ 0 → PadicInt.toZModPow (j+k) (x i) = r)
    (he : ε*L ≤ labelEntropy p w (fun i => window (j+k) L (x i))) :
    ‖∑ i, (w i : ℂ) * fourier h (ZMod.toAddCircle (window j (k+L) (a * x i)))‖ ≤
      1 - ε / 2 / 2 * (1 - Real.cos (2 * π / ((p : ℝ)^L))) := by
  let g := fun i => window (j+k) L (x i)
  let y := fun u : ZMod (p^L) => (r.val : PadicInt p) + (p : PadicInt p)^(j+k) * u.val
  have hy : ∀ u, PadicInt.toZModPow (j+k) (y u) = r := by
    intro u
    have hz : PadicInt.toZModPow (j+k) ((p : PadicInt p)^(j+k)) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simp [y, hz]
  have hg : ∀ u, window (j+k) L (y u) = u := by
    intro u
    dsimp [y]
    rw [window_prefix _ _ _ (ZMod.val_lt r), map_natCast, ZMod.natCast_zmod_val]
  rw [label_entropy_eq] at he
  have hb := window_contraction j k h hh hhv a ha y r hy hg (labelMass w g)
    (mass_nonneg hw g) (mass_sum hs g) (ε/2)
    (spread_of_entropy hL hε hv _ (mass_nonneg hw g) (mass_sum hs g) he)
  rw [complex_transfer w g (fun u => fourier h (ZMod.toAddCircle (window j (k+L) (a * y u))))] at hb
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) hb
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  have eq : PadicInt.toZModPow (j+(k+L)) (x i) =
      PadicInt.toZModPow (j+(k+L)) (y (g i)) := by
    rw [← Nat.add_assoc, prefix_window_eq, hr i hi, hy, hg]
  simp only [window, map_mul, eq]

theorem conditional_phase (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (j k : ℕ) {L v : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε : ε ≤ 1) (hv : Real.logb p 2 + v ≤ ε*L/2)
    (h : ℤ) (hh : h ≠ 0) (hhv : padicValNat p h.natAbs ≤ v)
    (a : PadicInt p) (ha : IsUnit a) (i : Ω) :
    let f := fun t => PadicInt.toZModPow j (x t)
    ‖∑ t, (givenLabel w f (f i) t : ℂ) *
        fourier h (ZMod.toAddCircle (window j (k+L) (a * x t)))‖ ≤
      1 - ε / 2 / 2 * (1 - Real.cos (2 * π / ((p : ℝ)^L))) * goodChance w x ε k L j i := by
  intro f
  let u := fun t => PadicInt.toZModPow (j+k) (x t)
  have href : ∀ s t, u s = u t → f s = f t :=
    fun s t e => congrArg Prod.fst ((prefix_window_eq j k (x s) (x t)).mp e)
  let z := fun t => fourier h (ZMod.toAddCircle (window j (k+L) (a * x t)))
  let κ := ε / 2 / 2 * (1 - Real.cos (2 * π / ((p : ℝ)^L)))
  let W := givenLabel w f (f i)
  have hW := given_nonneg hw f (f i)
  have e : 1 - κ * goodChance w x ε k L j i =
      ∑ s, W s * (1 - κ * goodPrefix w x ε L (j+k) s) := by
    unfold goodChance
    simp_rw [mul_sub, mul_one, sum_sub_distrib, mul_sum, mul_left_comm κ]
    rw [show ∑ s, W s = 1 from given_sum hs _ _]
  rw [← tower_complex hw f u href (f i) z, e]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro s _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW s)]
  by_cases hz : w s = 0
  · simp [W, givenLabel, hz]
  apply mul_le_mul_of_nonneg_left _ (hW s)
  unfold goodPrefix
  dsimp only
  split
  · rename_i he
    rw [mul_one]
    refine fine_contraction (given_nonneg hw u (u s)) (given_sum hs u (u s)) x j k hL
      hε hv h hh hhv a ha (u s) ?_ he
    intro t ht
    have hm := ne_of_gt (lt_of_lt_of_le ((hw s).lt_of_ne (Ne.symm hz)) (mass_ge hw u s))
    by_contra ne
    change u t ≠ u s at ne
    simp [givenLabel, hm, ne] at ht
  · rw [mul_zero, sub_zero]
    exact mean_norm_le (given_nonneg hw _ _) (given_sum hs _ _) z
      (fun t => by simp [z, fourier_apply])

end SignedPowerCriterionEquidistributionPositiveEntropy
