/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Haar

/-!
# Lower dimension from a block decoder

If the first L n digits of an encoded point determine k n digits of
the input for every n, the inverse on the range is Hölder.
Multiplication by a fixed positive integer preserves the lower bound.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open scoped NNReal
open Metric
variable {p k L : ℕ} [hp : Fact p.Prime]

theorem congr_norm (x y : PadicInt p) (n : ℕ) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ ‖x-y‖ ≤ (p : ℝ)^(-(n : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]

private theorem decode_norm (hL : 0 < L) (x y u v : PadicInt p) (hne : u ≠ v)
    (h : ∀ n : ℕ, PadicInt.toZModPow (L*n) u = PadicInt.toZModPow (L*n) v →
      PadicInt.toZModPow (k*n) x = PadicInt.toZModPow (k*n) y) :
    ‖x-y‖ ≤ (p : ℝ)^k * ‖u-v‖ ^ ((k : ℝ)/L) := by
  let t := (u-v).valuation
  have hn := sub_ne_zero.mpr hne
  have hv : PadicInt.toZModPow (L*(t/L)) u = PadicInt.toZModPow (L*(t/L)) v := by
    rw [congr_norm, PadicInt.norm_le_pow_iff_le_valuation _ hn]
    exact Nat.mul_div_le t L
  refine ((congr_norm _ _ _).mp (h _ hv)).trans ?_
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  rw [PadicInt.norm_eq_zpow_neg_valuation hn, ← Real.rpow_neg_natCast,
    ← Real.rpow_neg_natCast, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp0.le,
    ← Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  have ht : (t : ℝ) ≤ (L : ℝ) * (↑(t/L) + 1) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hL |>.mp (Nat.lt_succ_self (t/L))).le.trans_eq
      (Nat.mul_comm _ _)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  push_cast
  change -(↑k * ↑(t/L) : ℝ) ≤ (k : ℝ) + -↑t * (↑k/↑L)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)]

theorem decoder_on_dimension (hk : 0 < k) (hL : 0 < L) (f : PadicInt p → PadicInt p)
    (hf : ∀ x y n, PadicInt.toZModPow (L*n) (f x) = PadicInt.toZModPow (L*n) (f y) →
      PadicInt.toZModPow (k*n) x = PadicInt.toZModPow (k*n) y) :
    ∀ E : Set (PadicInt p), dimH E = 1 →
    ENNReal.ofReal ((k : ℝ) / L) ≤ dimH (f '' E) := by
  intro E hE
  have hi : Function.Injective f := by
    intro x y h
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have he := hf x y n (by rw [h])
    have hle := Nat.le_mul_of_pos_left n hk
    rw [← PadicInt.cast_toZModPow _ _ hle x, ← PadicInt.cast_toZModPow _ _ hle y, he]
  let g := Function.invFun f
  have hg : Function.LeftInverse g f := Function.leftInverse_invFun hi
  let r : ℝ≥0 := (k : ℝ≥0) / L
  have hr : 0 < r := by unfold r; positivity
  have HH : HolderOnWith ((p : ℝ≥0)^k) r g (Set.range f) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hg x, hg y]
    by_cases h : x = y
    · simp [h]
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [dist_eq_norm, NNReal.coe_pow, NNReal.coe_natCast, r, NNReal.coe_div]
    exact decode_norm hL x y _ _ (hi.ne h) (hf x y)
  have he : g '' (f '' E) = E := by
    rw [Set.image_image, show (fun x => g (f x)) = id from funext hg, Set.image_id]
  have hb := (HH.mono (Set.image_subset_range f E)).dimH_image_le hr
  rw [he, hE, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
    (Or.inl ENNReal.coe_ne_top), one_mul] at hb
  rwa [← ENNReal.ofReal_coe_nnreal, show (r : ℝ) = (k : ℝ) / L by simp [r]] at hb

theorem decoder_dimension (hk : 0 < k) (hL : 0 < L) (f : PadicInt p → PadicInt p)
    (hf : ∀ x y n, PadicInt.toZModPow (L*n) (f x) = PadicInt.toZModPow (L*n) (f y) →
      PadicInt.toZModPow (k*n) x = PadicInt.toZModPow (k*n) y) :
    ENNReal.ofReal ((k : ℝ) / L) ≤ dimH (Set.range f) := by
  simpa using decoder_on_dimension hk hL f hf Set.univ full_dimH

theorem scale_dimension {D : ℕ} (hD : 0 < D) (E : Set (PadicInt p)) :
    dimH E ≤ dimH ((fun x : PadicInt p => (D : PadicInt p) * x) '' E) := by
  have h : AntilipschitzWith (‖(D : PadicInt p)‖₊⁻¹)
      (fun x : PadicInt p => (D : PadicInt p) * x) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    have h0 : (D : PadicInt p) ≠ 0 := by exact_mod_cast hD.ne'
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_inv, coe_nnnorm,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h0)]
  exact h.le_dimH_image E

end SignedPowerCriterionEquidistributionPositiveEntropy
