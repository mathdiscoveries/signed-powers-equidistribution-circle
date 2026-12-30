/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Polynomial

/-!
# High-entropy rows

Choose the final block size first to handle all frequencies of a given
polynomial. The number of roles then controls the error on good rows,
uniformly in the number of extra low digits.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset Submodule
open scoped Real

theorem draw_good (p : ℕ) [hp : Fact p.Prime] (g : C(UnitAddCircle, ℂ))
    (hg : g ∈ span ℂ (Set.range (@fourier (1 : ℝ))))
    {ε δ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hδ : 0 < δ) :
    ∃ L r : ℕ, 0 < L ∧ 0 < r ∧
      ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∀ (x : Ω → PadicInt p) (A : Fin r → ℕ) (k : ℕ)
        (a : Fin r → PadicInt p), (∀ b, IsUnit (a b)) → ∀ (c : UnitAddCircle) (i : Ω),
      (r : ℝ) * ε ≤ ∑ b, goodChance w x ε k L (A b) i →
      ‖draw w x A (k+L) a c i g - ∫ z, g z ∂circleLebesgue.toMeasure‖ ≤ δ := by
  obtain ⟨S,η,hη,ht⟩ := finite_test g hg hδ
  let v := S.sup fun h => padicValNat p h.natAbs
  obtain ⟨n,hn⟩ := exists_nat_gt ((Real.logb p 2 + v) * 2 / ε)
  let L := n+1
  have hL : 0 < L := Nat.succ_pos _
  have hv : Real.logb p 2 + v ≤ ε*L/2 := by
    have h := (div_lt_iff₀ hε).mp hn
    simp only [L, Nat.cast_add, Nat.cast_one]
    linarith
  have hpL : 2 ≤ (p : ℝ)^L := by
    exact_mod_cast (show 2 ≤ p^L from hp.out.two_le.trans (le_self_pow₀ hp.out.pos hL.ne'))
  let κ := ε / 2 / 2 * (1 - Real.cos (2 * π / ((p : ℝ)^L)))
  have hκ : 0 < κ := by
    have he : 2 * π / ((p : ℝ)^L) ≤ π := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ)^L)]
      nlinarith [Real.pi_pos]
    have hx := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl he (by positivity)
    rw [Real.cos_zero] at hx
    exact mul_pos (by positivity) (sub_pos.mpr hx)
  obtain ⟨m,hm⟩ := exists_nat_gt (-Real.log η / (κ * ε))
  refine ⟨L, m+1, hL, Nat.succ_pos _, ?_⟩
  intro Ω _ w hw hs x A k a ha c i hi
  apply draw_close hw hs x A k hL hε' hv a ha c i g S η δ
    (fun _ hh => le_sup (f := fun h : ℤ => padicValNat p h.natAbs) hh) _ (ht 1 zero_le_one)
  rw [← Real.le_log_iff_exp_le hη]
  have h := (div_lt_iff₀ (mul_pos hκ hε)).mp hm
  have hu := mul_le_mul_of_nonneg_left hi hκ.le
  change -κ * _ ≤ _
  push_cast at hu
  nlinarith [mul_pos hκ hε]

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {L r : ℕ}

/-- Integrate a lower bound for an arbitrary test of the resampled sum.
The improved bound is needed only when the row passes the probability threshold. -/
theorem draw_row_lower (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (A : Fin r → ℕ) (k M N : ℕ)
    (hL : 0 < L) (hr : 0 < r) (h : ∀ b, A b + M + k + L ≤ N)
    (a : Fin r → PadicInt p) (c : ℕ → UnitAddCircle) (g : C(UnitAddCircle, ℂ))
    {ε m U : ℝ} (hε : 0 ≤ ε) (hm : ∀ z, m ≤ (g z).re) (hU : m ≤ U)
    (hgood : ∀ j ∈ range M, ∀ i, (r : ℝ) * ε ≤
      ∑ b, goodChance w x ε k L (A b+j) i →
      U ≤ (draw w x (fun b => A b+j) (k+L) a (c j) i g).re) :
    M * m + (U-m) * (labelEntropy p w (fun i => PadicInt.toZModPow N (x i)) -
      (N - (M : ℝ)) - 2*M*ε) ≤
      (∑ j ∈ range M, ∑ i, (w i : ℂ) * draw w x (fun b => A b+j) (k+L) a (c j) i g).re := by
  have hb := row_frequency hw hs x hε hL hr k M N A h
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hU)) _).trans
  rw [show (M : ℝ) * m = ∑ _j ∈ range M, m by simp, mul_sum, ← sum_add_distrib, Complex.re_sum]
  apply sum_le_sum
  intro j hj
  have hsum : m = ∑ i, w i * m := by rw [← sum_mul, hs, one_mul]
  conv => lhs; lhs; rw [hsum]
  rw [mul_sum, ← sum_add_distrib, Complex.re_sum]
  apply sum_le_sum
  intro i _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_left_comm (U-m), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  split
  · rw [mul_one, add_sub_cancel]
    exact hgood j hj i ‹_›
  · rw [mul_zero, add_zero]
    exact draw_lower hw hs _ _ _ _ _ _ _ hm

end SignedPowerCriterionEquidistributionPositiveEntropy
