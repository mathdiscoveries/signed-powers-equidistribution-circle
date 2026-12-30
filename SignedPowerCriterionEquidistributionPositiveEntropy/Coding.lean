/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Definitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Coding binary sequences into the circle

The real radix series intertwines the shift and multiplication modulo one.
A zero in the shifted sequence ensures that the first symbol can be recovered,
including when the base is two.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


local notation "Ω" => ℕ → Fin 2
local notation "shift" => fun x : Ω => fun i : ℕ => x (i+1)
local notation "𝕋" => AddCircle (1 : ℝ)

/-- Real radix series for a binary sequence in base p. -/
def radix (p : ℕ) (x : Ω) : ℝ :=
  ∑' i : ℕ, ((x i).val : ℝ) * (p : ℝ)⁻¹ ^ (i+1)

variable {p : ℕ} [hp : Fact p.Prime]

theorem radix_nonneg (p : ℕ) (x : Ω) : 0 ≤ radix p x :=
  tsum_nonneg (fun _ => by positivity)

private theorem majorant (x : Ω) (i : ℕ) :
    ((x i).val : ℝ) * (p : ℝ)⁻¹ ^ (i+1) ≤ (1/2 : ℝ) ^ i * (1/2) := by
  rw [← pow_succ]
  have h : (p : ℝ) ≥ 2 := by exact_mod_cast hp.out.two_le
  refine (mul_le_of_le_one_left (by positivity) ?_).trans (pow_le_pow_left₀
    (by positivity) (by rw [← one_div]; gcongr) _)
  exact_mod_cast Nat.le_of_lt_succ (x i).isLt

private theorem majorant_sum : HasSum (fun i : ℕ => (1/2 : ℝ) ^ i * (1/2)) 1 := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_right (1/2) using 1
  norm_num

private theorem series_summable (x : Ω) :
    Summable (fun i : ℕ => ((x i).val : ℝ) * (p : ℝ)⁻¹ ^ (i+1)) :=
  .of_nonneg_of_le (fun _ => by positivity) (majorant x) majorant_sum.summable

theorem radix_le (x : Ω) : radix p x ≤ 1 :=
  ((series_summable x).tsum_le_tsum (majorant x)
    majorant_sum.summable).trans_eq majorant_sum.tsum_eq

theorem radix_lt {x : Ω} (hx : ∃ i, x i = 0) : radix p x < 1 := by
  obtain ⟨i,hi⟩ := hx
  apply lt_of_lt_of_eq _ majorant_sum.tsum_eq
  apply Summable.tsum_lt_tsum_of_nonneg (i := i) (fun _ => by positivity)
    (majorant x) _ majorant_sum.summable
  simp [hi]

omit hp in
theorem radix_measurable : Measurable (radix p) := by
  unfold radix
  exact .tsum (fun i => by fun_prop)

theorem radix_step (x : Ω) :
    (p : ℝ) * radix p x = ((x 0).val : ℝ) + radix p ((shift) x) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold radix
  rw [(series_summable (p := p) x).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · simp only [zero_add, pow_one]; field_simp
  · apply tsum_congr
    intro i
    rw [pow_succ _ (i+1)]
    field_simp

omit hp in
theorem radix_map : Measurable (fun x : Ω => (radix p x : 𝕋)) :=
  AddCircle.measurable_mk'.comp radix_measurable

theorem radix_semiconj : Function.Semiconj (fun x => (radix p x : 𝕋)) shift (timesMap p) := by
  intro x
  change (radix p ((shift) x) : 𝕋) = p • (radix p x : 𝕋)
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, radix_step, QuotientAddGroup.mk_add]
  have h : (((x 0).val : ℝ) : 𝕋) = 0 := by
    rw [← mul_one ((x 0).val : ℝ), ← nsmul_eq_mul, QuotientAddGroup.mk_nsmul,
      AddCircle.coe_period, smul_zero]
  rw [h, zero_add]

/-- Binary observation given by cutting the standard representative at 1/p. -/
def readBit (p : ℕ) (z : 𝕋) : Fin 2 :=
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  if p * (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) < 1 then 0 else 1

theorem readBit_measurable (p : ℕ) : Measurable (readBit p) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hm : Measurable (fun z : 𝕋 => (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  exact Measurable.ite (measurableSet_lt (measurable_const.mul hm) measurable_const)
    measurable_const measurable_const

theorem readBit_radix {x : Ω} (hx : ∃ i, (shift) x i = 0) :
    readBit p (radix p x) = x 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hx' : ∃ i, x i = 0 := by obtain ⟨i,hi⟩ := hx; exact ⟨i+1,hi⟩
  have h : radix p x ∈ Set.Ico (0:ℝ) (0+1) := ⟨radix_nonneg _ _, by simpa using radix_lt hx'⟩
  unfold readBit
  rw [AddCircle.equivIco_coe_eq h]
  simp only [radix_step]
  have hs := radix_lt (p := p) hx
  have hn := radix_nonneg p ((shift) x)
  generalize x 0 = b
  fin_cases b <;> simp [hs, not_lt.mpr hn]

end SignedPowerCriterionEquidistributionPositiveEntropy
