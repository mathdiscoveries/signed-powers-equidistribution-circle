/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Phases
public import Mathlib.Data.Nat.PadicValNat

/-!
# Character fibers and products

Division of the modulus by the gcd handles frequencies divisible by p.
The bound on each fiber is enough for the last-block estimate. We also
assemble the exponential bound for products of conditional means.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open scoped Real
open Finset

theorem frequency_fiber {N : ℕ} [NeZero N] (h : ℤ) (g : ZMod N → ZMod N)
    (hg : Function.Injective g) (z : ZMod N) :
    (univ.filter (fun u => z = h * g u)).card ≤ Nat.gcd N h.natAbs := by
  let d := Nat.gcd N h.natAbs
  have hn := NeZero.pos N
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hd' : d ∣ N := Nat.gcd_dvd_left _ _
  have he : d * (N / d) = N := Nat.mul_div_cancel' hd'
  have hq : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hn hd') hd
  apply le_trans _ (card_range d).le
  apply card_le_card_of_injOn (fun u => (g u).val / (N / d))
  · intro u _
    rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul hq, he]
    exact ZMod.val_lt _
  intro u hu v hv heq
  have hmul := ((mem_filter.mp hu).2).symm.trans (mem_filter.mp hv).2
  have hnat : (h.natAbs : ZMod N) * g u = (h.natAbs : ZMod N) * g v := by
    cases h
    · simpa using hmul
    · simp at hmul ⊢
      linear_combination -hmul
  have hm : h.natAbs * (g u).val ≡ h.natAbs * (g v).val [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hnat
  have hr : (g u).val % (N/d) = (g v).val % (N/d) := hm.cancel_left_div_gcd hn
  apply hg
  apply ZMod.val_injective
  conv => lhs; rw [← Nat.mod_add_div (g u).val (N/d)]
  dsimp only at heq
  rw [hr, heq, Nat.mod_add_div]

theorem block_contraction {p L v : ℕ} [hp : Fact p.Prime] (h : ℤ) (hh : h ≠ 0)
    (hv : padicValNat p h.natAbs ≤ v)
    (a b : ZMod (p^L)) (ha : IsUnit a)
    (w : ZMod (p^L) → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (α : ℝ)
    (hg : ∀ S : Finset (ZMod (p^L)), S.card ≤ p^v → ∑ i ∈ S, w i ≤ 1 - α) :
    ‖∑ i, (w i : ℂ) * ZMod.stdAddChar ((h : ZMod (p^L)) * (a*i + b))‖ ≤
      1 - α / 2 * (1 - Real.cos (2 * π / ((p : ℝ)^L))) := by
  rw [← Nat.cast_pow]
  refine phase_contraction w hw hs (fun i => (h : ZMod (p^L)) * (a*i + b)) α (fun i => hg _ ?_)
  refine (frequency_fiber h (fun u => a*u + b)
    (fun _ _ he => ha.mul_right_inj.mp (add_right_cancel he)) _).trans ?_
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp.out).mp (Nat.gcd_dvd_left (p^L) h.natAbs)
  rw [hk]
  apply Nat.pow_le_pow_right hp.out.pos
  apply le_trans _ hv
  rw [← Nat.pow_dvd_iff_le_padicValNat hp.out.ne_one (Int.natAbs_ne_zero.mpr hh), ← hk]
  exact Nat.gcd_dvd_right _ _

/-- Averaging the last-block contraction over the finer prefixes. -/
theorem conditional_contraction {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (z : ι → ℂ) (G : Finset ι) (κ : ℝ)
    (hG : ∀ i ∈ G, ‖z i‖ ≤ 1 - κ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖∑ i, (w i : ℂ) * z i‖ ≤ 1 - κ * ∑ i ∈ G, w i := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, (w i - κ * (if i ∈ G then w i else 0)) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      split
      next hi => nlinarith [mul_le_mul_of_nonneg_left (hG i hi) (hw i)]
      next => simpa using mul_le_mul_of_nonneg_left (hz i) (hw i)
    _ = _ := by rw [sum_sub_distrib, hs, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem product_contraction {ι : Type*} [Fintype ι] (z : ι → ℂ) (b : ι → ℝ)
    (κ : ℝ) (hz : ∀ i, ‖z i‖ ≤ 1 - κ * b i) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖c * ∏ i, z i‖ ≤ Real.exp (-κ * ∑ i, b i) := by
  rw [norm_mul, hc, one_mul, norm_prod, mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (hz i).trans ?_)
  linarith [Real.add_one_le_exp (-κ * b i)]

end SignedPowerCriterionEquidistributionPositiveEntropy
