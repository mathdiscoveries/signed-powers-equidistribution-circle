/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Modular
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Contraction for a finite phase distribution

We bound the squared modulus by summing over two draws. A bound on the
mass of each fiber of the phase map gives the explicit loss in Section 3.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open scoped Real ComplexConjugate
open Finset

variable {N : ℕ} [NeZero N]

theorem phase_gap (z : ZMod N) (hz : z ≠ 0) :
    (ZMod.stdAddChar z).re ≤ Real.cos (2 * π / N) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re]
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hlo : (1 : ℝ) ≤ z.val := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero z).mp hz)
  have hhi : (z.val : ℝ) + 1 ≤ N := by exact_mod_cast z.val_lt
  rw [← mul_div_assoc]
  by_cases h : 2 * π * z.val / N ≤ π
  · apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hlo) hn.le
  · rw [← Real.cos_two_pi_sub (2 * π * z.val / N)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left hhi Real.pi_pos.le]

private theorem phase_pair (x y : ZMod N) :
    ZMod.stdAddChar x * conj (ZMod.stdAddChar y) = ZMod.stdAddChar (x-y) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  congr 1
  apply mul_left_cancel₀ (show ZMod.stdAddChar y ≠ 0 from Circle.coe_ne_zero _)
  rw [Complex.mul_conj, ← Complex.sq_norm, ZMod.stdAddChar_apply, Circle.norm_coe,
    ← ZMod.stdAddChar_apply, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]
  norm_num

variable {ι : Type*} [Fintype ι]

private theorem phase_square (w : ι → ℝ) (f : ι → ZMod N) :
    ‖∑ i, (w i : ℂ) * ZMod.stdAddChar (f i)‖ ^ 2 =
      ∑ i, w i * ∑ j, w j * (ZMod.stdAddChar (f i - f j)).re := by
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
    map_sum, sum_mul, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, Complex.re_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul, Complex.conj_ofReal, ← phase_pair, mul_mul_mul_comm, mul_assoc,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

theorem phase_contraction (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (f : ι → ZMod N) (α : ℝ)
    (hf : ∀ i, ∑ j ∈ univ.filter (fun j => f i = f j), w j ≤ 1 - α) :
    ‖∑ i, (w i : ℂ) * ZMod.stdAddChar (f i)‖ ≤
      1 - α / 2 * (1 - Real.cos (2 * π / N)) := by
  let c := Real.cos (2 * π / N)
  have hc : 0 ≤ 1 - c := sub_nonneg.mpr (Real.cos_le_one _)
  have h (i : ι) : ∑ j, w j * (ZMod.stdAddChar (f i - f j)).re ≤ 1 - α * (1-c) := by
    calc
      _ ≤ ∑ j, (w j * c + (if f i = f j then w j else 0) * (1-c)) := by
        refine sum_le_sum fun j _ => ?_
        split
        next he =>
          rw [he, sub_self, AddChar.map_zero_eq_one, Complex.one_re]
          exact le_of_eq (by ring)
        next he =>
          rw [zero_mul, add_zero]
          exact mul_le_mul_of_nonneg_left (phase_gap _ (sub_ne_zero.mpr he)) (hw j)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, hs, ← sum_filter]
        linarith [mul_le_mul_of_nonneg_right (hf i) hc]
  have hsq := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  rw [← phase_square, ← sum_mul, hs, one_mul] at hsq
  change _ ≤ 1 - α / 2 * (1 - c)
  nlinarith [sq_nonneg (‖∑ i, (w i : ℂ) * ZMod.stdAddChar (f i)‖ - 1)]

end SignedPowerCriterionEquidistributionPositiveEntropy
