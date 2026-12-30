/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Weyl
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Lower approximation on an arc

A continuous function supported inside an open grid cell can retain an
arbitrarily large proportion of its Haar mass. We use the closed interval
obtained by removing the same short segment from each end.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Set

theorem arc_bump {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ f : C(UnitAddCircle, ℝ), (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, t ∉ Ioo a b → f t = 0) ∧
      (1 - δ) * (b-a) ≤ ∫ z, f z ∂circleLebesgue.toMeasure := by
  let u := (b-a)*δ/2
  have hu : 0 < u := by unfold u; exact half_pos (mul_pos (sub_pos.mpr hab) hδ)
  have hu' : a+u ≤ b-u := by unfold u; nlinarith
  let π : ℝ → UnitAddCircle := (↑)
  let K := π '' Icc (a+u) (b-u)
  have hπ : Continuous π := AddCircle.continuous_mk' 1
  have ho : IsOpenMap π := QuotientAddGroup.isOpenMap_coe
  have hK : IsClosed K := (isCompact_Icc.image hπ).isClosed
  have hs : K ⊆ π '' Ioo a b :=
    image_mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨f,hf,hf',hf''⟩ := exists_continuous_zero_one_of_isClosed
    (ho _ isOpen_Ioo).isClosed_compl hK (disjoint_compl_left.mono_right hs)
  refine ⟨f,hf'',?_,?_⟩
  · intro t ht h
    apply hf
    rintro ⟨x,hx,he⟩
    have hx' : x ∈ Ico 0 (0+(1 : ℝ)) := ⟨ha.trans hx.1.le, by simpa using hx.2.trans_le hb⟩
    have ht' : t ∈ Ico 0 (0+(1 : ℝ)) := by simpa using ht
    exact h ((AddCircle.coe_eq_coe_iff_of_mem_Ico hx' ht').mp he ▸ hx)
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change _ ≤ ∫ z, f z ∂AddCircle.haarAddCircle
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.integral_preimage 0, zero_add]
  have hsub : Icc (a+u) (b-u) ⊆ Ioc (0 : ℝ) 1 :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hi : Integrable (fun x : ℝ => f (π x)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (f.continuous.comp hπ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, (Icc (a+u) (b-u)).indicator (fun _ => (1 : ℝ)) x := by
      rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left hsub, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le hu']
      unfold u
      ring
    _ ≤ _ := by
      apply integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Icc) hi
      intro x
      by_cases hx : x ∈ Icc (a+u) (b-u)
      · rw [indicator_of_mem hx]
        exact le_of_eq (hf' (show π x ∈ K from mem_image_of_mem _ hx)).symm
      · rw [indicator_of_notMem hx]
        exact (hf'' _).1

end SignedPowerCriterionEquidistributionPositiveEntropy
