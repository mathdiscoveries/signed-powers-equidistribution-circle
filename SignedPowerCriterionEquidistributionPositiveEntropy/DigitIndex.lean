/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Coding
public import SignedPowerCriterionEquidistributionPositiveEntropy.Modular
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Circle cylinders

The integer part of the scaled representative records a block of digits.
Reduction modulo a power of p reads the last digits of this block.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


local notation "𝕋" => AddCircle (1 : ℝ)
open Function
variable {p : ℕ} [hp : Fact p.Prime]

/-- The canonical representative in the half-open interval from zero to one. -/
def rep (z : 𝕋) : ℝ := AddCircle.equivIco (1 : ℝ) 0 z

theorem rep_range (z : 𝕋) : 0 ≤ rep z ∧ rep z < 1 := by
  simpa [rep] using (AddCircle.equivIco (1 : ℝ) 0 z).property

@[simp] theorem coe_rep (z : 𝕋) : (rep z : 𝕋) = z := AddCircle.coe_equivIco

/-- Integer represented by the first n digits, with terminating expansions at endpoints. -/
def digitIndex (p n : ℕ) (z : 𝕋) : ℕ := ⌊(p : ℝ)^n * rep z⌋₊

theorem index_measurable (p n : ℕ) : Measurable (digitIndex p n) := by
  have h : Measurable rep :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  exact (measurable_const.mul h).nat_floor

theorem index_lt (n : ℕ) (z : 𝕋) : digitIndex p n z < p^n := by
  have hp0 := hp.out.pos
  unfold digitIndex
  rw [Nat.floor_lt (mul_nonneg (by positivity) (rep_range z).1), Nat.cast_pow]
  exact mul_lt_of_lt_one_right (by positivity) (rep_range z).2

theorem times_iterate (p n : ℕ) (z : 𝕋) :
    (timesMap p)^[n] z = p^n • z := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, pow_succ', mul_smul]; rfl

theorem rep_iterate (p n : ℕ) (z : 𝕋) :
    rep ((timesMap p)^[n] z) = (p : ℝ)^n * rep z - digitIndex p n z := by
  have h : (p : ℝ)^n * rep z - digitIndex p n z ∈ Set.Ico (0 : ℝ) (0+1) := by
    unfold digitIndex
    exact ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (by positivity) (rep_range z).1)),
      by linarith [Nat.lt_floor_add_one ((p : ℝ)^n * rep z)]⟩
  have hn (k : ℕ) : ((k : ℝ) : 𝕋) = 0 := by
    rw [← mul_one (k : ℝ), ← nsmul_eq_mul, QuotientAddGroup.mk_nsmul,
      AddCircle.coe_period, smul_zero]
  have he : (((p : ℝ)^n * rep z - digitIndex p n z : ℝ) : 𝕋) = (timesMap p)^[n] z := by
    rw [QuotientAddGroup.mk_sub, hn, sub_zero, ← Nat.cast_pow, ← nsmul_eq_mul,
      QuotientAddGroup.mk_nsmul, coe_rep, times_iterate]
  rw [← he, rep, AddCircle.equivIco_coe_eq h]

theorem index_add (p n j : ℕ) (z : 𝕋) :
    digitIndex p (n+j) z = p^j * digitIndex p n z + digitIndex p j ((timesMap p)^[n] z) := by
  have h := rep_iterate p (n+j) z
  rw [Nat.add_comm n j, iterate_add_apply, rep_iterate, rep_iterate, pow_add,
    Nat.add_comm j n] at h
  apply Nat.cast_injective (R := ℝ)
  push_cast
  linarith

theorem index_inj {n : ℕ} {z y : 𝕋} (h : digitIndex p n z = digitIndex p n y)
    (he : (timesMap p)^[n] z = (timesMap p)^[n] y) : z = y := by
  have hp0 := hp.out.pos
  have hh := congrArg rep he
  rw [rep_iterate, rep_iterate, h] at hh
  have hr := mul_left_cancel₀ (by positivity : (p : ℝ)^n ≠ 0) (sub_left_inj.mp hh)
  simpa using congrArg (fun r : ℝ => (r : 𝕋)) hr

theorem index_diam {n : ℕ} {z y : 𝕋} (h : digitIndex p n z = digitIndex p n y) :
    dist z y < 1 / (p : ℝ)^n := by
  have hp0 := hp.out.pos
  have h₁ := rep_range ((timesMap p)^[n] z)
  have h₂ := rep_range ((timesMap p)^[n] y)
  rw [rep_iterate, h] at h₁
  rw [rep_iterate] at h₂
  rw [dist_eq_norm]
  have hh : ‖((rep z - rep y : ℝ) : 𝕋)‖ ≤ ‖rep z - rep y‖ :=
    QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))
  rw [QuotientAddGroup.mk_sub, coe_rep, coe_rep] at hh
  refine lt_of_le_of_lt hh ?_
  rw [Real.norm_eq_abs, lt_div_iff₀' (by positivity), ← abs_of_pos
    (by positivity : 0 < (p : ℝ)^n), ← abs_mul, abs_lt]
  constructor <;> linarith

theorem index_residue (n j : ℕ) (z : 𝕋) :
    PadicInt.toZModPow j (digitIndex p (n+j) z : PadicInt p) =
      (digitIndex p j ((timesMap p)^[n] z) : ZMod (p^j)) := by
  rw [index_add, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

theorem index_window (n j q : ℕ) (z : 𝕋) :
    window j q (digitIndex p (n+(j+q)) z : PadicInt p) =
      (digitIndex p q ((timesMap p)^[n] z) : ZMod (p^q)) := by
  have hp0 := hp.out.pos
  rw [window, index_residue, ZMod.val_natCast, Nat.mod_eq_of_lt (index_lt _ _),
    Nat.add_comm j q, index_add p q j, Nat.add_comm (p^j * _),
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (index_lt _ _), zero_add]

end SignedPowerCriterionEquidistributionPositiveEntropy
