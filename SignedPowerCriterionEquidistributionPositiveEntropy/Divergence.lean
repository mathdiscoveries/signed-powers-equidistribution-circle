/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Definitions

/-!
# Finite divergence and bounded tests

Equation (2) is used only when the second law is positive throughout the
support of the first. This includes a joint probability and its product
of marginals. Zero numerators contribute zero in all finite sums.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset Real
variable {ι : Type} [Fintype ι]

private theorem root_log_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < a → 0 < b) :
    (√a - √b) ^ 2 ≤ a * Real.log (a / b) - a + b := by
  rcases ha.eq_or_lt with he|ha'
  · rw [← he,Real.sqrt_zero,zero_mul]; simp [Real.sq_sqrt hb]
  have hb' := h ha'
  have hg := Real.log_le_sub_one_of_pos (show 0 < √b / √a by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_sqrt hb,Real.log_sqrt ha] at hg
  have he : a * (√b / √a) = √a * √b := by
    rw [← mul_div_assoc,div_eq_iff (by positivity : √a ≠ 0)]
    nlinarith [congrArg (fun t => t * √b) (Real.sq_sqrt ha)]
  rw [Real.log_div ha'.ne' hb'.ne']
  have hm := mul_le_mul_of_nonneg_left hg ha
  rw [mul_sub,mul_sub,he] at hm
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem root_divergence {p : ℝ} (hp : 1 < p) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha' : ∑ i, a i = 1) (hb' : ∑ i, b i = 1)
    (h : ∀ i, 0 < a i → 0 < b i) :
    ∑ i, (√(a i) - √(b i))^2 ≤
      Real.log p * ∑ i, a i * Real.logb p (a i / b i) := by
  refine (sum_le_sum (s := univ) (fun i _ => root_log_bound (ha i) (hb i) (h i))).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,ha',hb',sub_add_cancel,mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  unfold Real.logb
  have := (Real.log_pos hp).ne'
  field_simp

theorem divergence_nonneg {p : ℝ} (hp : 1 < p) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha' : ∑ i, a i = 1) (hb' : ∑ i, b i = 1)
    (h : ∀ i, 0 < a i → 0 < b i) :
    0 ≤ ∑ i, a i * Real.logb p (a i / b i) := by
  have h₁ := root_divergence hp a b ha hb ha' hb' h
  exact nonneg_of_mul_nonneg_right
    ((sum_nonneg fun _ _ => sq_nonneg _).trans h₁) (Real.log_pos hp)

theorem finite_divergence {p : ℝ} (hp : 1 < p) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha' : ∑ i, a i = 1) (hb' : ∑ i, b i = 1)
    (h : ∀ i, 0 < a i → 0 < b i) :
    (∑ i, |a i - b i|) ≤ 2 * √(Real.log p * ∑ i, a i * Real.logb p (a i / b i)) := by
  have h₁ := root_divergence hp a b ha hb ha' hb' h
  have h₂ : ∑ i, (√(a i) + √(b i))^2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * a i + 2 * b i) := by
        exact sum_le_sum fun i _ => by
          nlinarith [sq_nonneg (√(a i) - √(b i)), Real.sq_sqrt (ha i), Real.sq_sqrt (hb i)]
      _ = 4 := by rw [sum_add_distrib,← mul_sum,← mul_sum,ha',hb']; norm_num
  have he : ∀ i, |a i - b i| = (√(a i) + √(b i)) * |√(a i) - √(b i)| := by
    intro i
    have hh := add_nonneg (Real.sqrt_nonneg (a i)) (Real.sqrt_nonneg (b i))
    rw [← abs_of_nonneg hh,← abs_mul,show (√(a i) + √(b i)) * (√(a i) - √(b i)) = (√(a i))^2 - (√(b i))^2 by ring,Real.sq_sqrt (ha i),Real.sq_sqrt (hb i)]
  simp_rw [he]
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ _ _).trans ?_
  simp_rw [sq_abs]
  exact mul_le_mul ((Real.sqrt_le_sqrt h₂).trans (by apply Real.sqrt_le_iff.mpr; norm_num))
    (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _) (by norm_num)

/-- Apply the finite divergence estimate to one conditional test. -/
theorem test_divergence {p : ℝ} (hp : 1 < p) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha' : ∑ i, a i = 1) (hb' : ∑ i, b i = 1)
    (h : ∀ i, 0 < a i → 0 < b i) (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖(∑ i, (a i : ℂ) * f i) - ∑ i, (b i : ℂ) * f i‖ ≤
      2 * √(Real.log p * ∑ i, a i * Real.logb p (a i / b i)) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans
    (finite_divergence hp a b ha hb ha' hb' h))
  intro i _
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf i)

/-- The range bound in the chain argument uses the uniform comparison law. -/
theorem entropy_range_bound {p : ℝ} (hp : 1 < p) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∑ i, a i = 1) :
    -(∑ i, a i * Real.logb p (a i)) ≤ Real.logb p (Fintype.card ι) := by
  have hl : 0 < Fintype.card ι := by
    by_contra! he
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)
    simp at ha'
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hl
  let b := fun _ : ι => (Fintype.card ι : ℝ)⁻¹
  have hb : ∑ i, b i = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have hd := divergence_nonneg hp a b ha (fun i => (inv_pos.mpr hn).le)
    ha' hb (fun _ _ => inv_pos.mpr hn)
  have he : ∀ i, a i * Real.logb p (a i / b i) =
      a i * Real.logb p (a i) + a i * Real.logb p (Fintype.card ι) := by
    intro i
    by_cases hi : a i = 0
    · simp [hi]
    unfold b
    rw [div_inv_eq_mul,Real.logb_mul hi hn.ne',mul_add]
  simp_rw [he] at hd
  rw [sum_add_distrib,← sum_mul,ha',one_mul] at hd
  linarith

end SignedPowerCriterionEquidistributionPositiveEntropy
