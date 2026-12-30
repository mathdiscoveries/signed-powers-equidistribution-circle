/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Divergence

/-!
# Information as a drop of entropy

At a fixed prefix, let a be the law of the current window, b its
conditional laws for the future vector and c their mixture. Replacing
the window by an independent draw changes the joint law to the product
of a and c. All distributions in this calculation have finite alphabets.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] {p : ℝ}
  {a : ι → ℝ} {b : ι → κ → ℝ} {c : κ → ℝ}

omit [Fintype κ] in
private theorem mix_support (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j)
    (hc : ∀ j, ∑ i, a i * b i j = c j)
    (i : ι) (j : κ) (h : 0 < a i * b i j) : 0 < a i * c j := by
  have h₁ := pos_of_mul_pos_left h (hb i j)
  apply mul_pos h₁
  rw [← hc j]
  exact h.trans_le (single_le_sum (fun i _ => mul_nonneg (ha i) (hb i j)) (mem_univ i))

theorem mixture_identity (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j)
    (hc : ∀ j, ∑ i, a i * b i j = c j) :
    (∑ z : ι × κ, (a z.1 * b z.1 z.2) *
      Real.logb p ((a z.1 * b z.1 z.2) / (a z.1 * c z.2))) =
    -(∑ j, c j * Real.logb p (c j)) -
      ∑ i, a i * (-(∑ j, b i j * Real.logb p (b i j))) := by
  have he : ∀ i j, a i * b i j * Real.logb p (a i * b i j / (a i * c j)) =
      a i * (b i j * Real.logb p (b i j)) - a i * b i j * Real.logb p (c j) := by
    intro i j
    rcases (ha i).eq_or_lt with h|h
    · simp [← h]
    rcases (hb i j).eq_or_lt with g|g
    · simp [← g]
    have h' := mix_support ha hb hc i j (mul_pos h g)
    rw [mul_div_mul_left _ _ h.ne', Real.logb_div g.ne' (pos_of_mul_pos_right h' h.le).ne']
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [he, sum_sub_distrib, ← mul_sum, mul_neg, sum_neg_distrib]
  rw [sum_comm (f := fun i j => a i * b i j * Real.logb p (c j))]
  simp_rw [← sum_mul,hc]
  ring

private theorem mixture_laws (ha : ∀ i, 0 ≤ a i) (ha' : ∑ i, a i = 1)
    (hb : ∀ i j, 0 ≤ b i j) (hb' : ∀ i, ∑ j, b i j = 1)
    (hc : ∀ j, ∑ i, a i * b i j = c j) :
    (∀ j, 0 ≤ c j) ∧ (∑ z : ι × κ, a z.1 * b z.1 z.2) = 1 ∧
      (∑ z : ι × κ, a z.1 * c z.2) = 1 := by
  have hsum : (∑ i, ∑ j, a i * b i j) = 1 := by simp [← mul_sum,hb',ha']
  have h₁ : ∑ j, c j = 1 := by simp_rw [← hc]; rw [sum_comm,hsum]
  refine ⟨fun j => ?_,by rw [Fintype.sum_prod_type,hsum],?_⟩
  · rw [← hc j]
    exact sum_nonneg fun i _ => mul_nonneg (ha i) (hb i j)
  · simp [Fintype.sum_prod_type, ← mul_sum,h₁,ha']

/-- Concavity for the extra conditioning variable in a chain argument. -/
theorem mixture_entropy (hp : 1 < p) (ha : ∀ i, 0 ≤ a i) (ha' : ∑ i, a i = 1)
    (hb : ∀ i j, 0 ≤ b i j) (hb' : ∀ i, ∑ j, b i j = 1)
    (hc : ∀ j, ∑ i, a i * b i j = c j) :
    ∑ i, a i * (-(∑ j, b i j * Real.logb p (b i j))) ≤
      -(∑ j, c j * Real.logb p (c j)) := by
  obtain ⟨h₀,h₁,h₂⟩ := mixture_laws ha ha' hb hb' hc
  rw [← sub_nonneg,← mixture_identity ha hb hc]
  exact divergence_nonneg hp _ _ (fun z => mul_nonneg (ha z.1) (hb z.1 z.2))
    (fun z => mul_nonneg (ha z.1) (h₀ z.2)) h₁ h₂ (fun z => mix_support ha hb hc z.1 z.2)

/-- Local replacement cost in the sampling lemma. -/
theorem mixture_test (hp : 1 < p) (ha : ∀ i, 0 ≤ a i) (ha' : ∑ i, a i = 1)
    (hb : ∀ i j, 0 ≤ b i j) (hb' : ∀ i, ∑ j, b i j = 1)
    (hc : ∀ j, ∑ i, a i * b i j = c j)
    (f : ι × κ → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ‖(∑ z : ι × κ, ((a z.1 * b z.1 z.2 : ℝ) : ℂ) * f z) -
      ∑ z : ι × κ, ((a z.1 * c z.2 : ℝ) : ℂ) * f z‖ ≤
      2 * Real.sqrt (Real.log p * (-(∑ j, c j * Real.logb p (c j)) -
        ∑ i, a i * (-(∑ j, b i j * Real.logb p (b i j))))) := by
  obtain ⟨h₀,h₁,h₂⟩ := mixture_laws ha ha' hb hb' hc
  rw [← mixture_identity ha hb hc]
  exact test_divergence hp _ _ (fun z => mul_nonneg (ha z.1) (hb z.1 z.2))
    (fun z => mul_nonneg (ha z.1) (h₀ z.2)) h₁ h₂ (fun z => mix_support ha hb hc z.1 z.2) f hf

end SignedPowerCriterionEquidistributionPositiveEntropy
