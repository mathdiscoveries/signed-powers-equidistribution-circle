/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.RowFrequency

/-!
# Predictors and conditional block entropy

The best single guess on each prefix bounds the weight of prefixes
where a conditional window has low entropy.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Fintype Ω] {w : Ω → ℝ}

private theorem high_entropy {α : Type} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (g : Ω → α) (B : ℕ) (h : ∀ a, labelMass w g a ≤ ((p : ℝ)^B)⁻¹) :
    (B : ℝ) ≤ labelEntropy p w g := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [labelEntropy, le_neg]
  calc
    _ ≤ ∑ i, w i * -(B : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rcases (hw i).eq_or_lt with hi|hi
      · rw [← hi, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ hi.le
      have he := Real.logb_le_logb_of_le hp' (hi.trans_le (mass_ge hw g i)) (h (g i))
      rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one hp',mul_one] at he
      exact he
    _ = _ := by rw [← sum_mul, hs, one_mul]

theorem chance_deficit (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (k L j B : ℕ) (ε η : ℝ) (he : ε * L ≤ B)
    (hm : ∀ u : ZMod (p^(j+k)) → ZMod (p^L),
      (∑ i, if window (j+k) L (x i) = u (PadicInt.toZModPow (j+k) (x i)) then w i else 0) ≤ η) :
    (∑ i, w i * (1 - goodChance w x ε k L j i)) ≤ (p : ℝ)^B * η := by
  let f := fun i => PadicInt.toZModPow (j+k) (x i)
  let g := fun i => window (j+k) L (x i)
  let m a := labelMass (givenLabel w f a) g
  choose u _ hu using fun a => exists_max_image univ (m a) univ_nonempty
  have hp0 := hp.out.pos
  have hpB : 0 < (p : ℝ)^B := by positivity
  have hb (i) : 1 - goodPrefix w x ε L (j+k) i ≤ (p : ℝ)^B * m (f i) (u (f i)) := by
    have hn := given_nonneg hw f (f i)
    have hn' : 0 ≤ m (f i) (u (f i)) := mass_nonneg hn g _
    unfold goodPrefix
    dsimp only
    split
    · rw [sub_self]; exact mul_nonneg hpB.le hn'
    next hh =>
      rw [sub_zero, ← div_le_iff₀' hpB, one_div]
      by_contra! hl
      exact hh (he.trans (high_entropy hn (given_sum hs f (f i)) g B
        (fun a => (hu (f i) a (mem_univ _)).trans hl.le)))
  simp only [goodChance,mul_sub,mul_one,sum_sub_distrib, given_mean hw]
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, w i * ((p : ℝ)^B * m (f i) (u (f i))) := by
      refine sum_le_sum fun i _ => ?_
      simpa [mul_sub] using mul_le_mul_of_nonneg_left (hb i) (hw i)
    _ = (p : ℝ)^B * ∑ i, (if g i = u (f i) then w i else 0) := by
      simp_rw [mul_left_comm (w _) ((p : ℝ)^B), ← mul_sum]
      congr 1
      rw [← mass_transfer w f (fun a => m a (u a))]
      unfold m labelMass
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      change (∑ a, labelMass w f a * (@ite ℝ (g i = u a) (Classical.propDecidable _) (givenLabel w f a i) 0)) = _
      rw [sum_eq_single (f i)]
      · simp [mul_ite, mass_given hw]
      · intro a _ ha; simp [mul_ite, mass_given hw, Ne.symm ha]
      · simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm u) hpB.le

end SignedPowerCriterionEquidistributionPositiveEntropy
