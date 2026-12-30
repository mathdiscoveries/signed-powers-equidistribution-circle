/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.DigitIndex
public import SignedPowerCriterionEquidistributionPositiveEntropy.Return
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Finite predictors

When each event is determined by the image up to a null set, compact cores
of a finite partition have disjoint images. A sufficiently fine digit index
then distinguishes their labels.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


local notation "𝕋" => AddCircle (1 : ℝ)
variable {p : ℕ} [hp : Fact p.Prime] {μ : Measure 𝕋} [IsProbabilityMeasure μ]
  {α : Type} [Fintype α]

private theorem separate {A B : Set 𝕋} (ha : IsCompact A) (hb : IsCompact B)
    (hd : Disjoint A B) :
    ∀ᶠ j in atTop, ∀ x ∈ A, ∀ y ∈ B, digitIndex p j x ≠ digitIndex p j y := by
  obtain ⟨r,hr,h⟩ := Metric.exists_pos_forall_lt_edist ha hb.isClosed hd
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hl : Tendsto (fun j : ℕ => 1 / (p : ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp')
  filter_upwards [hl.eventually (gt_mem_nhds (show 0 < (r : ℝ) from hr))] with j hj
  intro x hx y hy he
  have hs := h x hx y hy
  rw [edist_dist] at hs
  exact (not_lt_of_ge (show ENNReal.ofReal (dist x y) ≤ (r : ℝ≥0∞) by
    simpa using ENNReal.ofReal_le_ofReal ((index_diam he).trans hj).le)) hs

theorem finite_predictor (f : 𝕋 → α) (hf : ∀ a, MeasurableSet {z | f z = a})
    (ht : ∀ C, MeasurableSet C → ∃ B, MeasurableSet B ∧ C =ᵐ[μ] timesMap p ⁻¹' B)
    {η : ℝ} (hη : 0 < η) :
    ∃ (j : ℕ) (g : ℕ → α), μ.real {z | f z ≠ g (digitIndex p j (timesMap p z))} ≤ η := by
  let : Nonempty α := ⟨f 0⟩
  choose B _hB hB using fun a => ht _ (hf a)
  have ha : ∀ᵐ z ∂μ, ∀ a, f z = a ↔ timesMap p z ∈ B a :=
    ae_all_iff.mpr fun a => (hB a).mono fun _ h => iff_of_eq h
  obtain ⟨L,hs,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  let A (a : α) := {z | f z = a} \ L
  have hc : 0 < (Fintype.card α : ℝ) := by positivity
  have hd := div_pos hη hc
  choose K hK hkc hμ using fun a => ((hf a).diff hm).exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr hd).ne'
  have hk (a : α) := (hkc a).image (show Continuous (timesMap p) from continuous_nsmul p)
  have hdj (a b : α) (hab : a ≠ b) : Disjoint (timesMap p '' K a) (timesMap p '' K b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have ha' := not_not.mp (mt (@hs x) (hK a hx).2)
    have hb' := not_not.mp (mt (@hs y) (hK b hy).2)
    have hb'' := (hb' b).mp (hK b hy).1
    rw [he] at hb''
    exact hab ((show f x = a from (hK a hx).1).symm.trans ((ha' b).mpr hb''))
  have hsep : ∀ᶠ j in atTop, ∀ a b, a ≠ b → ∀ x ∈ timesMap p '' K a,
      ∀ y ∈ timesMap p '' K b, digitIndex p j x ≠ digitIndex p j y :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun hab => separate (hk a) (hk b) (hdj a b hab)
  obtain ⟨j,hj⟩ := hsep.exists
  let R (i : ℕ) (a : α) := ∃ x ∈ K a, digitIndex p j (timesMap p x) = i
  let g (i : ℕ) := if h : ∃ a, R i a then h.choose else f 0
  refine ⟨j,g,?_⟩
  have hsub : {z | f z ≠ g (digitIndex p j (timesMap p z))} ⊆ L ∪ ⋃ a, A a \ K a := by
    intro z hz
    refine or_iff_not_imp_left.mpr fun hL => Set.mem_iUnion.mpr ⟨f z, ⟨rfl,hL⟩, fun h => ?_⟩
    let i := digitIndex p j (timesMap p z)
    have hi : ∃ a, R i a := ⟨f z,z,h,rfl⟩
    change f z ≠ g i at hz
    rw [show g i = hi.choose by simp [g,hi]] at hz
    obtain ⟨y,hy,he⟩ := hi.choose_spec
    exact hj _ _ hz _ ⟨z,h,rfl⟩ _ ⟨y,hy,rfl⟩ he.symm
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [show μ.real L = 0 by simp [measureReal_def,hn], zero_add]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
    (g := fun _ => η / Fintype.card α) fun a _ => ?_).trans ?_)
  · simpa [measureReal_def,A,ENNReal.toReal_ofReal hd.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμ a).le
  · simp [mul_div_cancel₀ _ hc.ne']

end SignedPowerCriterionEquidistributionPositiveEntropy
