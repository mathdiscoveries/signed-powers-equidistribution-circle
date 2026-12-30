/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Definitions

/-!
# Finite random subsets in the sampling lemma

A product expansion gives a distribution on subsets with the required
inclusion probabilities. Pairwise disjoint future sets give uncorrelated
indicators under this distribution. This calculation uses no independence
of the original digit prefixes.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {ι α : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ}

open Finset

theorem subset_distribution (ι : Type) [Fintype ι] [DecidableEq ι]
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    ∃ w : Finset ι → ℝ, (∀ S, 0 ≤ w S) ∧ ∑ S, w S = 1 ∧
      (∀ F : Finset ι, (∑ S, w S * (if F ⊆ S then 1 else 0)) = ρ ^ F.card) ∧
      (∑ S, w S * S.card) = Fintype.card ι * ρ := by
  let w := fun S : Finset ι => (∏ _ ∈ S, ρ) * ∏ _ ∈ Sᶜ, (1 - ρ)
  have h : ∀ F : Finset ι, (∑ S, w S * (if F ⊆ S then 1 else 0)) = ρ ^ F.card := by
    intro F
    let g := fun i => if i ∈ F then (0 : ℝ) else 1 - ρ
    have he : ∏ i, (ρ + g i) = ρ ^ F.card := by
      have e : ∀ i, ρ + g i = if i ∈ F then ρ else 1 := by
        intro i
        unfold g
        split <;> ring
      simp_rw [e]
      rw [prod_ite_mem_eq,prod_const]
    rw [← he,Fintype.prod_add (fun _ => ρ) g]
    apply sum_congr rfl
    intro S _
    by_cases hs : F ⊆ S
    · have hg : ∀ i ∈ Sᶜ, g i = 1 - ρ :=
        fun i hi => ite_eq_right (fun h => mem_compl.mp hi (hs h))
      rw [ite_eq_left hs, mul_one, prod_congr rfl hg]
    · obtain ⟨i,hi,hni⟩ := not_subset.mp hs
      rw [ite_eq_right hs, prod_eq_zero (mem_compl.mpr hni) (show g i = 0 from ite_eq_left hi),
        mul_zero,mul_zero]
  refine ⟨w,fun S => mul_nonneg (prod_nonneg fun _ _ => hρ)
    (prod_nonneg fun _ _ => sub_nonneg.mpr hρ'), by simpa using h ∅,h,?_⟩
  have he : ∀ S : Finset ι, (S.card : ℝ) =
      ∑ i : ι, if ({i} : Finset ι) ⊆ S then (1 : ℝ) else 0 := by
    intro S
    simp [singleton_subset_iff]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  simp_rw [h]
  simp

/-- Variance calculation for a single role at one fixed prefix length.
The number of tuples is the cardinality of T. -/
theorem inclusion_variance (w : Finset ι → ℝ) (hw : ∑ S, w S = 1)
    (h : ∀ F : Finset ι, (∑ S, w S * (if F ⊆ S then 1 else 0)) = ρ ^ F.card)
    (T : Finset α) (F : α → Finset ι) (k : ℕ) (hk : ∀ t ∈ T, (F t).card = k)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (F i) (F j)) :
    (∑ S, w S * ((∑ t ∈ T, if F t ⊆ S then (1 : ℝ) else 0) - T.card * ρ ^ k) ^ 2) =
      T.card * ρ ^ k * (1 - ρ ^ k) := by
  let X := fun (i : α) (S : Finset ι) => if F i ⊆ S then (1 : ℝ) else 0
  let Y := fun i S => X i S - ρ ^ k
  have hxy : ∀ i j, ∑ S, w S * (X i S * X j S) = ρ ^ (F i ∪ F j).card := by
    intro i j
    rw [← h]
    refine sum_congr rfl fun S _ => ?_
    simp only [X,union_subset_iff]
    split_ifs <;> simp_all only [and_self, mul_one, mul_zero] <;> grind
  have hy : ∀ i ∈ T, ∀ j ∈ T, ∑ S, w S * (Y i S * Y j S) =
      ρ ^ (F i ∪ F j).card - (ρ ^ k)^2 := by
    intro i hi j hj
    have hx : ∀ i ∈ T, ∑ S, w S * X i S = ρ ^ k :=
      fun i hi => (h (F i)).trans (by rw [hk i hi])
    conv_lhs =>
      arg 2
      ext S
      rw [show w S * (Y i S * Y j S) = w S * (X i S * X j S) -
        w S * X i S * ρ ^ k - w S * X j S * ρ ^ k + w S * (ρ ^ k)^2 by unfold Y; ring]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,hxy,
      ← sum_mul,← sum_mul,← sum_mul,hx i hi,hx j hj,hw]
    ring
  have hc : ∀ S, (∑ i ∈ T, X i S) - T.card * ρ ^ k = ∑ i ∈ T, Y i S := by
    intro S
    simp [Y,sum_sub_distrib]
  change (∑ S, w S * ((∑ i ∈ T, X i S) - T.card * ρ ^ k)^2) = _
  simp_rw [hc, sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ T, ρ ^ k * (1 - ρ ^ k) := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm, sum_eq_single_of_mem i hi]
      · rw [hy i hi i hi,union_idempotent,hk i hi]
        ring
      · intro j hj hji
        rw [hy i hi j hj,card_union_of_disjoint (hd i hi j hj hji.symm),
          hk i hi,hk j hj,pow_add]
        ring
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

end SignedPowerCriterionEquidistributionPositiveEntropy
