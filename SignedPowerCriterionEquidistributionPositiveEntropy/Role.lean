/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Replacement
public import SignedPowerCriterionEquidistributionPositiveEntropy.Sliding

/-!
# Sampling error for a fixed role

Combine random subset averaging with the square-root estimate for the
individual replacements. The argument allows arbitrary dependence between
the information function and the sampled number of tuples at a position.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset
variable {ι α : Type} [Fintype ι] [DecidableEq ι] {ρ q L p : ℝ} {k K : ℕ}

/-- One summand of the sampling error in (3), before normalization.
The parameter L bounds the entropy of one sampled letter. -/
theorem role_error (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hq : 0 ≤ q) (hK : 0 < K)
    (I : ι → Finset ι → ℝ) (hm : ∀ j, Monotone (I j))
    (hi : ∀ j S, I j S ∈ Set.Icc 0 q)
    (ht : ∀ S : Finset ι, ∑ j, I j S ≤ q * S.card * L)
    (T : ι → Finset α) (hT : ∀ j, (T j).card ≤ K) (F : ι → α → Finset ι)
    (hk : ∀ j t, t ∈ T j → (F j t).card = k)
    (hd : ∀ j i, i ∈ T j → ∀ t ∈ T j, i ≠ t → Disjoint (F j i) (F j t))
    (err : ι → α → ℝ) (herr : ∀ j, ∀ t ∈ T j,
      err j t ≤ 2 * Real.sqrt (Real.log p * I j (F j t))) :
    (∑ j, ∑ t ∈ T j, err j t) ≤
      2 * Real.sqrt (Real.log p) * (Fintype.card ι * (K : ℝ)) *
        Real.sqrt (q * ρ * L + q / Real.sqrt (K * ρ ^ k)) := by
  have ha := sampled_information hρ.le hρ' hq L I hm hi ht T hT F hk hd
  have hpos : 0 < (K : ℝ) * ρ ^ k := by positivity
  have he : (K : ℝ) * ρ ^ k / Real.sqrt (K * ρ ^ k) = Real.sqrt (K * ρ ^ k) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hpos).ne', ← sq, Real.sq_sqrt hpos.le]
  have hb : (∑ j, ∑ t ∈ T j, I j (F j t)) ≤ (Fintype.card ι : ℝ) * K *
      (q * ρ * L + q / Real.sqrt (K * ρ ^ k)) := by
    apply (mul_le_mul_iff_right₀ (pow_pos hρ k)).mp
    refine ha.trans_eq ?_
    conv_lhs =>
      rhs
      rhs
      rhs
      rw [← he]
    ring
  have hc := role_sqrt_bound T (fun j t => I j (F j t))
    (fun j t _ => (hi _ _).1) hT hb
  calc
    _ ≤ ∑ j, ∑ t ∈ T j, 2 * Real.sqrt (Real.log p) * Real.sqrt (I j (F j t)) := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro t ht'
      rw [mul_assoc,← Real.sqrt_mul' _ (hi _ _).1]
      exact herr j t ht'
    _ ≤ _ := by
      simp_rw [← mul_sum]
      rw [mul_assoc (2 * Real.sqrt (Real.log p))]
      exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- The bound can be made arbitrarily small by first fixing the inclusion
probability, then allowing sufficiently many rows. -/
theorem role_error_small (q L p : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ K : ℕ in atTop,
      2 * Real.sqrt (Real.log p) *
        Real.sqrt (q * ρ * L + q / Real.sqrt ((K : ℝ) * ρ ^ k)) < ε := by
  have hcont : Continuous (fun ρ => 2 * Real.sqrt (Real.log p) *
      Real.sqrt (q * ρ * L)) := by fun_prop
  have he : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      2 * Real.sqrt (Real.log p) * Real.sqrt (q * ρ * L) < ε :=
    ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hε))
  have hp : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hl : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < 1 :=
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1) : ∀ᶠ ρ : ℝ in 𝓝 0, ρ < 1).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ,h,hρ,hρ'⟩ := (he.and (hp.and hl)).exists
  change 0 < ρ at hρ
  refine ⟨ρ,hρ,hρ',?_⟩
  have ht : Tendsto (fun K : ℕ => (K : ℝ) * ρ ^ k) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (pow_pos hρ k)
  have hz := tendsto_const_nhds (x := q) |>.div_atTop (Real.tendsto_sqrt_atTop.comp ht)
  have hu := ((tendsto_const_nhds (x := q * ρ * L)).add hz).sqrt.const_mul
    (2 * Real.sqrt (Real.log p))
  exact hu.eventually (gt_mem_nhds (by simpa using h))

end SignedPowerCriterionEquidistributionPositiveEntropy
