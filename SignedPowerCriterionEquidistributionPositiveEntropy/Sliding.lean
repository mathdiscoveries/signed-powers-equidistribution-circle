/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Information
public import SignedPowerCriterionEquidistributionPositiveEntropy.Divergence

/-!
# Sliding windows of residual entropy

Write the information in a window as a drop of the residual entropy
of the sampled variables. Summing separately at each offset gives a
telescoping sum, with one initial entropy bound per offset.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset
variable {ι : Type} [Fintype ι]

/-- This is the overlapping-window step of (4), abstracted from the
specific family of conditional entropies. -/
theorem sliding_drop (H : ℕ → ℝ) (n q : ℕ) {B : ℝ}
    (hu : ∀ i < q, H i ≤ B) (hl : ∀ i < q, 0 ≤ H (n + i)) :
    (∑ j ∈ range n, (H j - H (j + q))) ≤ q * B := by
  have ht : ∀ m t : ℕ,
      (∑ j ∈ range m, (H (j + t) - H (j + 1 + t))) = H t - H (m + t) := by
    intro m t
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      ring
  induction q with
  | zero => simp
  | succ q ih =>
    have hb := ih (fun i hi => hu i (by omega)) (fun i hi => hl i (by omega))
    have he : ∀ j, H j - H (j + (q+1)) =
        (H j - H (j+q)) + (H (j+q) - H (j+1+q)) := by
      intro j
      rw [show j+1+q = j+(q+1) by omega]
      ring
    simp_rw [he]
    rw [sum_add_distrib,ht,Nat.cast_succ]
    linarith [hu q (by omega), hl q (by omega)]

/-- Use the initial law of the sampled variables to bound the residual
entropy drop. The alphabet bound is expressed as a power of Q. -/
theorem sliding_entropy {p : ℝ} (hp : 1 < p) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∑ i, a i = 1)
    (Q m : ℕ) (hc : Fintype.card ι ≤ Q ^ m)
    (H : ℕ → ℝ) (n q : ℕ)
    (hu : ∀ i < q, H i ≤ -(∑ i, a i * Real.logb p (a i)))
    (hl : ∀ i < q, 0 ≤ H (n + i)) :
    (∑ j ∈ range n, (H j - H (j + q))) ≤ q * m * Real.logb p Q := by
  have hpos : 0 < Fintype.card ι := by
    by_contra! he
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)
    simp at ha'
  have hb : Real.logb p (Fintype.card ι) ≤ Real.logb p ((Q : ℝ) ^ m) :=
    Real.logb_le_logb_of_le hp (by exact_mod_cast hpos) (by exact_mod_cast hc)
  rw [Real.logb_pow] at hb
  rw [mul_assoc]
  exact sliding_drop H n q (fun i hi =>
    ((hu i hi).trans (entropy_range_bound hp a ha ha')).trans hb) hl

/-- The square-root step for one role of a hybrid argument. The normalized
information bound can come from the variance estimate in Information. -/
theorem role_sqrt_bound {α : Type} (T : ι → Finset α) (I : ι → α → ℝ)
    (hI : ∀ i, ∀ t ∈ T i, 0 ≤ I i t) {K : ℕ} (hK : ∀ i, (T i).card ≤ K)
    {B : ℝ} (hB : (∑ i, ∑ t ∈ T i, I i t) ≤ (Fintype.card ι : ℝ) * K * B) :
    (∑ i, ∑ t ∈ T i, Real.sqrt (I i t)) ≤ (Fintype.card ι : ℝ) * K * Real.sqrt B := by
  let U := univ.sigma T
  let f := fun x : Σ _ : ι, α => I x.1 x.2
  have hcard : (U.card : ℝ) ≤ (Fintype.card ι : ℝ) * K := by
    have hb : U.card ≤ Fintype.card ι * K := by
      rw [show U.card = ∑ i, (T i).card from card_sigma ..]
      simpa using sum_le_sum (s := univ) (fun i _ => hK i)
    exact_mod_cast hb
  have hsum : ∑ x ∈ U, f x ≤ (Fintype.card ι : ℝ) * K * B := by
    rw [sum_sigma]
    exact hB
  have hf : ∀ x ∈ U, 0 ≤ f x := fun x hx => hI x.1 _ (mem_sigma.mp hx).2
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul U
    (r := fun x => Real.sqrt (f x)) (f := fun _ => (1 : ℝ)) (g := f)
    (fun _ _ => zero_le_one) hf (fun x hx => by rw [Real.sq_sqrt (hf x hx), one_mul])
  rw [sum_const,nsmul_eq_mul,mul_one] at hcs
  have hh := hcs.trans (mul_le_mul hcard hsum (sum_nonneg hf) (by positivity))
  rw [sum_sigma] at hh
  refine (Real.le_sqrt_of_sq_le hh).trans_eq ?_
  rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

end SignedPowerCriterionEquidistributionPositiveEntropy
