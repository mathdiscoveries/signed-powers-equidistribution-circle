/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.ProductBound

/-!
# Drawing all windows independently at fixed observed prefixes

The conditional expectation here uses one independent sample per role,
with each law conditioned on the prefix of the same original observation.
Characters of the shifted sum factor into the window means.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset Real

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {r : ℕ}

/-- Expectation of a circle test at the sum of windows from independent
conditional draws, translated by c. The initial sample i fixes all prefixes. -/
def draw (w : Ω → ℝ) (x : Ω → PadicInt p) (A : Fin r → ℕ) (q : ℕ)
    (a : Fin r → PadicInt p) (c : UnitAddCircle) (i : Ω) (f : C(UnitAddCircle, ℂ)) : ℂ :=
  ∑ s : Fin r → Ω,
    ((∏ b, givenLabel w (fun t => PadicInt.toZModPow (A b) (x t))
      (PadicInt.toZModPow (A b) (x i)) (s b) : ℝ) : ℂ) *
    f (c + ∑ b, ZMod.toAddCircle (window (A b) q (a b * x (s b))))

theorem draw_lower (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (A : Fin r → ℕ) (q : ℕ) (a : Fin r → PadicInt p)
    (c : UnitAddCircle) (i : Ω) (f : C(UnitAddCircle, ℂ)) {m : ℝ} (hf : ∀ z, m ≤ (f z).re) :
    m ≤ (draw w x A q a c i f).re := by
  let W := fun b => givenLabel w (fun t => PadicInt.toZModPow (A b) (x t))
      (PadicInt.toZModPow (A b) (x i))
  have hW : ∑ s : Fin r → Ω, ∏ b, W b (s b) = 1 := by
    rw [← Fintype.prod_sum W]
    simp [W, given_sum hs]
  unfold draw
  rw [Complex.re_sum]
  calc
    m = ∑ s : Fin r → Ω, (∏ b, W b (s b)) * m := by rw [← sum_mul, hW, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro s _
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (hf _) (prod_nonneg fun _ _ => given_nonneg hw _ _ _)

theorem fourier_translate_sum (h : ℤ) (c : UnitAddCircle) (z : Fin r → UnitAddCircle) :
    fourier h (c + ∑ b, z b) = fourier h c * ∏ b, fourier h (z b) := by
  suffices ∀ S : Finset (Fin r),
      fourier h (c + ∑ b ∈ S, z b) = fourier h c * ∏ b ∈ S, fourier h (z b) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    rw [sum_insert hb, prod_insert hb, add_left_comm, mul_left_comm, ← ih]
    simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem draw_fourier (w : Ω → ℝ) (x : Ω → PadicInt p) (A : Fin r → ℕ)
    (q : ℕ) (a : Fin r → PadicInt p) (c : UnitAddCircle) (i : Ω) (h : ℤ) :
    draw w x A q a c i (fourier h) =
      fourier h c * ∏ b, windowMean w x (A b) q (a b)
        (fun u => fourier h (ZMod.toAddCircle u)) (x i) := by
  unfold windowMean draw
  rw [Fintype.prod_sum, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [fourier_translate_sum, prod_mul_distrib, Complex.ofReal_prod, mul_left_comm]

theorem draw_contraction (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (A : Fin r → ℕ) (k : ℕ) {L v : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε : ε ≤ 1) (hv : Real.logb p 2 + v ≤ ε*L/2)
    (h : ℤ) (hh : h ≠ 0) (hhv : padicValNat p h.natAbs ≤ v)
    (a : Fin r → PadicInt p) (ha : ∀ b, IsUnit (a b)) (c : UnitAddCircle) (i : Ω) :
    ‖draw w x A (k+L) a c i (fourier h)‖ ≤
      Real.exp (-(ε / 2 / 2 * (1 - Real.cos (2 * π / ((p : ℝ)^L)))) *
        ∑ b, goodChance w x ε k L (A b) i) := by
  rw [draw_fourier]
  exact product_contraction _ _ _
    (fun b => conditional_phase hw hs x (A b) k hL hε hv h hh hhv (a b) (ha b) i)
    _ (Circle.norm_coe _)

theorem draw_add (w : Ω → ℝ) (x : Ω → PadicInt p) (A : Fin r → ℕ) (q : ℕ)
    (a : Fin r → PadicInt p) (c : UnitAddCircle) (i : Ω) (f g : C(UnitAddCircle, ℂ)) :
    draw w x A q a c i (f + g) = draw w x A q a c i f + draw w x A q a c i g := by
  simp [draw, mul_add, sum_add_distrib]

theorem draw_smul (w : Ω → ℝ) (x : Ω → PadicInt p) (A : Fin r → ℕ) (q : ℕ)
    (a : Fin r → PadicInt p) (c : UnitAddCircle) (i : Ω) (b : ℂ) (f : C(UnitAddCircle, ℂ)) :
    draw w x A q a c i (b • f) = b * draw w x A q a c i f := by
  simp only [draw, ContinuousMap.smul_apply, smul_eq_mul, mul_sum, mul_left_comm b]

theorem draw_zero_frequency (hs : ∑ i, w i = 1) (x : Ω → PadicInt p) (A : Fin r → ℕ)
    (q : ℕ) (a : Fin r → PadicInt p) (c : UnitAddCircle) (i : Ω) :
    draw w x A q a c i (fourier 0) = 1 := by
  rw [draw_fourier]
  simp [windowMean, ← Complex.ofReal_sum, given_sum hs]

end SignedPowerCriterionEquidistributionPositiveEntropy
