/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Sampling

/-!
# Averaging the information over sampled future positions

The estimates here use a nonnegative monotone set function bounded
by the window length. In the sampling lemma this function is conditional
mutual information. Its deterministic sum bound is an input here.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset
variable {ι α : Type} [Fintype ι] [DecidableEq ι] {ρ q : ℝ} {k K : ℕ}

/-- Control a single group without separating the count from the information
by an independence assumption. -/
theorem group_information (hρ : 0 ≤ ρ) (hq : 0 ≤ q)
    (w : Finset ι → ℝ) (hw : ∀ S, 0 ≤ w S) (hw' : ∑ S, w S = 1)
    (h : ∀ F : Finset ι, (∑ S, w S * (if F ⊆ S then 1 else 0)) = ρ ^ F.card)
    (I : Finset ι → ℝ) (hm : Monotone I) (hi : ∀ S, I S ∈ Set.Icc 0 q)
    (T : Finset α) (hK : T.card ≤ K) (F : α → Finset ι)
    (hk : ∀ t ∈ T, (F t).card = k)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (F i) (F j)) :
    ρ ^ k * ∑ t ∈ T, I (F t) ≤
      K * ρ ^ k * ∑ S, w S * I S + q * Real.sqrt (K * ρ ^ k) := by
  let X := fun (t : α) (S : Finset ι) => if F t ⊆ S then (1 : ℝ) else 0
  let D := fun S => ∑ t ∈ T, X t S
  let A := fun S => D S - T.card * ρ ^ k
  have hvar : (∑ S, w S * (A S)^2) ≤ K * ρ ^ k := by
    refine (inclusion_variance w hw' h T F k hk hd).le.trans ?_
    have hK' : (T.card : ℝ) ≤ K := by exact_mod_cast hK
    exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans
      (mul_le_mul_of_nonneg_right hK' (by positivity))
  have hdev : ∑ S, w S * |A S| ≤ Real.sqrt (K * ρ ^ k) := by
    apply Real.le_sqrt_of_sq_le
    have hb := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (f := w) (g := fun S => w S * (A S)^2) (r := fun S => w S * |A S|)
      (fun S _ => hw S) (fun S _ => mul_nonneg (hw S) (sq_nonneg _))
      (fun S _ => by rw [mul_pow, sq_abs]; exact le_of_eq (by ring))
    rw [hw',one_mul] at hb
    exact hb.trans hvar
  calc
    _ = ∑ S, w S * ∑ t ∈ T, X t S * I (F t) := by
      simp_rw [mul_sum]
      rw [sum_comm (s := univ)]
      refine sum_congr rfl fun t ht => ?_
      simp_rw [← mul_assoc,← sum_mul]
      rw [show ∑ S, w S * X t S = ρ ^ k from (h (F t)).trans (by rw [hk t ht])]
    _ ≤ ∑ S, w S * (D S * I S) := by
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hw S)
      unfold D
      rw [sum_mul]
      refine sum_le_sum fun t _ => ?_
      unfold X
      split
      · simpa using hm (show F t ⊆ S from ‹_›)
      · simp
    _ ≤ ∑ S, (K * ρ ^ k * (w S * I S) + q * (w S * |A S|)) := by
      refine sum_le_sum fun S _ => ?_
      have hh : A S * I S ≤ |A S| * q :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hi S).1).trans
          (mul_le_mul_of_nonneg_left (hi S).2 (abs_nonneg _))
      have ht : (T.card : ℝ) * ρ ^ k * I S ≤ K * ρ ^ k * I S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hK) (by positivity)) (hi S).1
      have hb : D S * I S ≤ K * ρ ^ k * I S + |A S| * q := by
        rw [show D S = T.card * ρ ^ k + A S by unfold A; ring, add_mul]
        exact add_le_add ht hh
      exact (mul_le_mul_of_nonneg_left hb (hw S)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdev hq)

/-- Sum over base positions for one fixed role in the tuple.
The deterministic total information bound is the premise corresponding
to equation (4). -/
theorem sampled_information (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hq : 0 ≤ q)
    (L : ℝ) (I : ι → Finset ι → ℝ) (hm : ∀ j, Monotone (I j))
    (hi : ∀ j S, I j S ∈ Set.Icc 0 q)
    (ht : ∀ S : Finset ι, ∑ j, I j S ≤ q * S.card * L)
    (T : ι → Finset α) (hK : ∀ j, (T j).card ≤ K) (F : ι → α → Finset ι)
    (hk : ∀ j t, t ∈ T j → (F j t).card = k)
    (hd : ∀ j i, i ∈ T j → ∀ t ∈ T j, i ≠ t → Disjoint (F j i) (F j t)) :
    ρ ^ k * (∑ j, ∑ t ∈ T j, I j (F j t)) ≤
      K * ρ ^ k * (q * (Fintype.card ι * ρ) * L) +
        Fintype.card ι * (q * Real.sqrt (K * ρ ^ k)) := by
  obtain ⟨w,hw,hw',h,hs⟩ := subset_distribution ι hρ hρ'
  have hb : (∑ j, ∑ S, w S * I j S) ≤ q * (Fintype.card ι * ρ) * L := by
    rw [sum_comm,← hs, mul_sum, sum_mul]
    refine sum_le_sum fun S _ => ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (ht S) (hw S)).trans_eq (by ring)
  rw [mul_sum]
  refine (sum_le_sum (s := univ) (fun j _ =>
    group_information hρ hq w hw hw' h (I j) (hm j) (hi j) (T j) (hK j)
      (F j) (hk j) (hd j))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl

end SignedPowerCriterionEquidistributionPositiveEntropy
