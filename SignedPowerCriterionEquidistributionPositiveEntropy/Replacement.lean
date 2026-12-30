/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Mixture

/-!
# Replacement at the actual prefix

The same prefix distribution is used on both sides. At each prefix
the law of the future vector after replacement is the mixture of its
conditional laws from before replacement. Conditional laws on zero-mass
prefixes may be assigned arbitrarily subject to the mixture identity.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset
variable {γ ι κ : Type} [Fintype γ] [Fintype ι] [Fintype κ]

theorem prefix_replacement {p : ℝ} (hp : 1 < p)
    (w : γ → ℝ) (hw : ∀ u, 0 ≤ w u) (hw' : ∑ u, w u = 1)
    (a : γ → ι → ℝ) (b : γ → ι → κ → ℝ) (c : γ → κ → ℝ)
    (ha : ∀ u i, 0 ≤ a u i) (ha' : ∀ u, ∑ i, a u i = 1)
    (hb : ∀ u i j, 0 ≤ b u i j) (hb' : ∀ u i, ∑ j, b u i j = 1)
    (hc : ∀ u j, ∑ i, a u i * b u i j = c u j)
    (f : γ → ι × κ → ℂ) (hf : ∀ u z, ‖f u z‖ ≤ 1) :
    ‖(∑ u, (w u : ℂ) * ∑ z : ι × κ,
      ((a u z.1 * b u z.1 z.2 : ℝ) : ℂ) * f u z) -
      ∑ u, (w u : ℂ) * ∑ z : ι × κ, ((a u z.1 * c u z.2 : ℝ) : ℂ) * f u z‖ ≤
      2 * Real.sqrt (Real.log p * ((∑ u, w u * (-(∑ j, c u j * Real.logb p (c u j)))) -
        ∑ u, w u * ∑ i, a u i * (-(∑ j, b u i j * Real.logb p (b u i j))))) := by
  let D := fun u => -(∑ j, c u j * Real.logb p (c u j)) -
    ∑ i, a u i * (-(∑ j, b u i j * Real.logb p (b u i j)))
  have hd : ∀ u, 0 ≤ D u := fun u => sub_nonneg.mpr
    (mixture_entropy hp (ha u) (ha' u) (hb u) (hb' u) (hc u))
  let g := fun u => Real.log p * D u
  have hg : ∀ u, 0 ≤ g u := fun u => mul_nonneg (Real.log_pos hp).le (hd u)
  have hcs : (∑ u, w u * Real.sqrt (g u)) ≤ Real.sqrt (∑ u, w u * g u) := by
    apply Real.le_sqrt_of_sq_le
    have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := w) (g := fun u => w u * g u)
      (r := fun u => w u * Real.sqrt (g u)) (fun u _ => hw u)
      (fun u _ => mul_nonneg (hw u) (hg u)) (fun u _ => by
        rw [mul_pow,Real.sq_sqrt (hg u)]
        exact le_of_eq (by ring))
    rw [hw', one_mul] at hs
    exact hs
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ u, 2 * (w u * Real.sqrt (g u)) := by
      apply sum_le_sum
      intro u _
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (hw u),
        mul_left_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (mixture_test hp (ha u) (ha' u) (hb u) (hb' u) (hc u) (f u) (hf u)) (hw u)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
      have he : ∑ u, w u * g u = Real.log p * ∑ u, w u * D u := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ => mul_left_comm _ _ _
      rw [he]
      simp only [D,mul_sub,sum_sub_distrib]

end SignedPowerCriterionEquidistributionPositiveEntropy
