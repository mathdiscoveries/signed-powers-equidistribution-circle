/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.FiberLaw

/-!
# Coding rare exceptions

A reference distribution assigns a large mass to a blank symbol and
divides the remaining mass equally among corrections. The information
cost of a separate finite initial state is paid only once per block.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {X α β γ : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ]

theorem rare_code {p t η : ℝ} (hp : 1 < p) (ht : 0 < t) (ht' : t < 1) {N : ℕ}
    (f : X → β × (Fin N → Option α)) (hf : ∀ a, MeasurableSet (f ⁻¹' {a}))
    (g : X → γ) (hr : ∀ x y, f x = f y → g x = g y)
    (he : ∀ i, μ.real {x | (f x).2 i ≠ none} ≤ η) :
    (∑ a, -(μ.real (g ⁻¹' {a}) * Real.logb p (μ.real (g ⁻¹' {a})))) ≤
      Real.logb p (Fintype.card β) + N *
        (-Real.logb p (1-t) + η * -Real.logb p (t / Fintype.card α)) := by
  have ha : 0 < (Fintype.card α : ℝ) := by positivity
  have hb : 0 < (Fintype.card β : ℝ) := by positivity
  let u (a : Option α) := if a = none then 1-t else t / Fintype.card α
  have hu (a : Option α) : 0 < u a := by unfold u; split <;> [linarith; positivity]
  have hs : ∑ a, u a = 1 := by
    rw [Fintype.sum_option]
    simp [u, mul_div_cancel₀ _ ha.ne']
  let Q (a : β × (Fin N → Option α)) := (Fintype.card β : ℝ)⁻¹ * ∏ i, u (a.2 i)
  have hq (a) : 0 < Q a := mul_pos (by positivity) (prod_pos fun _ _ => hu _)
  have hsum : ∑ a, Q a = 1 := by
    unfold Q
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin N) a => u a), hs, prod_const_one]
    simp [hb.ne']
  refine (entropy_code hp hf g hr Q hq hsum).trans ?_
  let w (a) := μ.real (f ⁻¹' {a})
  have hw : ∑ a, w a = 1 := fiber_sum μ hf
  let c := -Real.logb p (1-t)
  let b := -Real.logb p (t / Fintype.card α)
  have hc : 0 ≤ c := neg_nonneg.mpr (Real.logb_nonpos hp (by linarith) (by linarith))
  have hble : t / Fintype.card α ≤ 1 := by
    rw [div_le_iff₀ ha, one_mul]
    exact ht'.le.trans (by exact_mod_cast Fintype.card_pos (α := α))
  have hbn : 0 ≤ b := neg_nonneg.mpr (Real.logb_nonpos hp (by positivity) hble)
  have hi (i : Fin N) : ∑ a, w a * -Real.logb p (u (a.2 i)) ≤ c + η * b := by
    calc
      _ ≤ ∑ a, (w a * c + (if a.2 i ≠ none then w a else 0) * b) := by
        refine sum_le_sum fun a _ => ?_
        have hwn : 0 ≤ w a := measureReal_nonneg
        by_cases h : a.2 i = none
        · simp [u,h,c]
        · simp only [u, ite_eq_right h, ite_eq_left h]
          exact le_add_of_nonneg_left (mul_nonneg hwn hc)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, hw, one_mul]
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_right _ hbn
        unfold w
        rw [fiber_event μ hf (fun a => a.2 i ≠ none)]
        exact he i
  have hl (a) : -Real.logb p (Q a) =
      Real.logb p (Fintype.card β) + ∑ i, -Real.logb p (u (a.2 i)) := by
    unfold Q
    rw [Real.logb_mul (by positivity) (prod_ne_zero_iff.mpr fun _ _ => (hu _).ne'),
      Real.logb_inv, Real.logb_prod _ _ (fun _ _ => (hu _).ne'),sum_neg_distrib]
    ring
  change (∑ a, w a * -Real.logb p (Q a)) ≤ _
  simp_rw [hl, mul_add, mul_sum]
  rw [sum_add_distrib, ← sum_mul, hw, one_mul, sum_comm]
  exact add_le_add le_rfl (by simpa [c,b] using sum_le_sum (s := univ) (fun i _ => hi i))

end SignedPowerCriterionEquidistributionPositiveEntropy
