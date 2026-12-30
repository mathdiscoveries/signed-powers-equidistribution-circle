/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Suffix
public import SignedPowerCriterionEquidistributionPositiveEntropy.Draw

/-!
# Average character contraction for reversed orbit samples

A small expected number of bad roles controls the exceptional contribution.
The character contraction handles every sample with at least half of the
roles good in conditional expectation.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset
open scoped Real
variable {p : ℕ} [hp : Fact p.Prime] {μ : ProbabilityMeasure UnitAddCircle}

private theorem average_decay {Ω : Type} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {r : ℕ} (hr : 0 < r) (d : Fin r → Ω → ℝ) (hd : ∀ b i, d b i ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hbad : ∀ b, ∑ i, w i * (1 - d b i) ≤ δ)
    (z : Ω → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (hg : ∀ i, (r : ℝ)/2 ≤ ∑ b, d b i → ‖z i‖ ≤ δ) :
    ‖∑ i, (w i : ℂ) * z i‖ ≤ 3 * δ := by
  have hr' : 0 < (r : ℝ) := by positivity
  have hu (i) : ‖z i‖ ≤ δ + (2/r) * ∑ b, (1 - d b i) := by
    by_cases h : (r : ℝ)/2 ≤ ∑ b, d b i
    · exact (hg i h).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sum_nonneg fun b _ => sub_nonneg.mpr (hd b i))))
    refine (hz i).trans (le_trans ?_ (le_add_of_nonneg_left hδ.le))
    rw [div_mul_eq_mul_div, le_div_iff₀ hr',sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  have hsum : ∑ i, w i * (∑ b, (1 - d b i)) ≤ (r : ℝ)*δ := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) fun b _ => hbad b
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i) (hw i))).trans ?_
  simp_rw [mul_add, mul_left_comm (w _) (2 / (r : ℝ)), sum_add_distrib, ← sum_mul, hs,
    one_mul, ← mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))).trans ?_
  field_simp
  linarith

theorem orbit_draw (hm : Ergodic (timesMap p) μ.toMeasure)
    (he : 0 < entropyBase p (timesMap p) μ) (h : ℤ) (hh : h ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L r : ℕ, 0 < L ∧ ∀ N k : ℕ, ∀ A : Fin (r+1) → ℕ, (∀ b, A b + k + L ≤ N) →
      ∀ a : Fin (r+1) → PadicInt p, (∀ b, IsUnit (a b)) →
      let w := fun i => μ.toMeasure.real (cylinderIndex p N ⁻¹' {i})
      let x := fun i : Fin (p^N) => (i.val : PadicInt p)
      ‖∑ i, (w i : ℂ) * ∏ b, windowMean w x (A b) (k+L) (a b)
        (fun u => fourier h (ZMod.toAddCircle u)) (x i)‖ ≤ 3 * δ := by
  let v := padicValNat p h.natAbs
  obtain ⟨B,hB⟩ := exists_nat_gt (2 * (Real.logb p 2 + v))
  obtain ⟨L,hd,hLB,hL⟩ := ((suffix_chance hm he B hδ).and
    ((eventually_ge_atTop B).and (eventually_gt_atTop 0))).exists
  have hL' : 0 < (L : ℝ) := by positivity
  have hB' : 0 < (B : ℝ) := lt_trans (by
    have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have := Real.logb_pos hp' (show (1 : ℝ) < 2 by norm_num)
    positivity) hB
  let ε := (B : ℝ)/L
  have he' : ε * L = B := div_mul_cancel₀ _ hL'.ne'
  have hv : Real.logb p 2 + v ≤ ε*L/2 := by rw [he']; linarith
  have hε : ε ≤ 1 := (div_le_one hL').mpr (by exact_mod_cast hLB)
  have hε' : 0 < ε := div_pos hB' hL'
  have hpL : 2 ≤ (p : ℝ)^L := by
    exact_mod_cast (show 2 ≤ p^L from hp.out.two_le.trans (le_self_pow₀ hp.out.pos hL.ne'))
  let κ := ε / 2 / 2 * (1 - Real.cos (2 * π / ((p : ℝ)^L)))
  have hκ : 0 < κ := by
    have hx : 2 * π / ((p : ℝ)^L) ≤ π := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ)^L)]
      nlinarith [Real.pi_pos]
    have hy := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hx (by positivity)
    rw [Real.cos_zero] at hy
    exact mul_pos (by positivity) (sub_pos.mpr hy)
  obtain ⟨r,hr⟩ := exists_nat_gt (-Real.log δ * 2 / κ)
  refine ⟨L,r,hL,?_⟩
  intro N k A hA a ha w x
  have hw (i) : 0 ≤ w i := measureReal_nonneg
  have hs : ∑ i, w i = 1 := fiber_sum _ (cylinder_fiber N)
  refine average_decay hw hs (Nat.succ_pos r) (fun b => goodChance w x ε k L (A b))
    (fun b => good_chance_le hw hs x ε k L (A b)) hδ
    (fun b => hd ε he'.le N k (A b) (hA b)) _ ?_ ?_
  · intro i
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun b _ =>
      windowMean_norm hw hs x (A b) _ (a b) _ (fun _ => (Circle.norm_coe _).le) _)
  intro i hi
  have hb := draw_contraction hw hs x A k hL hε hv h hh le_rfl a ha 0 i
  rw [draw_fourier, norm_mul, show ‖fourier h (0 : UnitAddCircle)‖ = 1 from
    Circle.norm_coe _, one_mul] at hb
  refine hb.trans ?_
  rw [← Real.le_log_iff_exp_le hδ]
  change -κ * _ ≤ _
  have hu := mul_le_mul_of_nonneg_left hi hκ.le
  push_cast at hu
  linarith [(div_lt_iff₀ hκ).mp hr]

end SignedPowerCriterionEquidistributionPositiveEntropy
