/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Branch

/-!
# Uniform smallness of injective branches

Ergodicity makes almost every trajectory hit the region of expansion.
A fixed time block therefore increases the mass of every sufficiently
large injective branch by a fixed positive amount.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Set Function
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} {D : Set X}

omit [StandardBorelSpace X] in
private theorem first_hit (ht : Ergodic T μ) (hd : MeasurableSet D) (hd' : μ D ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, μ.real {x | ∀ i < n, T^[i] x ∉ D} < ε := by
  let B (n : ℕ) := {x | ∀ i < n, T^[i] x ∉ D}
  have hb (n : ℕ) : MeasurableSet (B n) := by
    simp only [B, ofPred_forall]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter
      (fun _ => (ht.measurable.iterate i) hd.compl))
  have hm : Antitone B := fun _ _ h _ hx i hi => hx i (hi.trans_le h)
  have hsub : (⋂ n, B n) ⊆ T ⁻¹' (⋂ n, B n) := by
    intro x hx
    exact mem_iInter.mpr (fun n i hi => mem_iInter.mp hx (n+1) (i+1) (by omega))
  have h0 : μ (⋂ n, B n) = 0 := by
    rcases ht.ae_empty_or_univ_of_ae_le_preimage (MeasurableSet.iInter hb).nullMeasurableSet
      (Eventually.of_forall hsub) with h|h
    · rw [measure_congr h, measure_empty]
    · exact (hd' (measure_mono_null (show D ⊆ univ \ (⋂ n, B n) from
        fun x hx => ⟨mem_univ x, fun hh => mem_iInter.mp hh 1 0 (by decide) hx⟩)
          (ae_eq_set.mp h).2)).elim
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hb n).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [h0] at h
  have hh := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp h
  rw [ENNReal.toReal_zero] at hh
  exact (hh.eventually (gt_mem_nhds he)).exists

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem earlier {A : Set X} {n k : ℕ} (hi : InjOn T^[n] A) (hk : k ≤ n) :
    InjOn T^[k] A := by
  intro x hx y hy h
  apply hi hx hy
  rw [← Nat.sub_add_cancel hk, iterate_add_apply, iterate_add_apply, h]

private theorem hit_gain (ht : MeasurePreserving T μ μ)
    (hg : ∀ A, MeasurableSet A → InjOn T A →
      μ.real A + μ.real (A ∩ D) ≤ μ.real (T '' A))
    {A : Set X} (ha : MeasurableSet A) (n : ℕ) (hi : InjOn T^[n] A) :
    μ.real A + μ.real (A \ {x | ∀ i < n, T^[i] x ∉ D}) ≤ μ.real (T^[n] '' A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hii := earlier hi (Nat.le_succ n)
    have hm := ha.image_of_measurable_injOn (ht.measurable.iterate n) hii
    have he : InjOn T (T^[n] '' A) := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
      rw [hi hx hy (by simpa only [iterate_succ_apply'] using h)]
    have h := hg _ hm he
    simp only [image_image, ← iterate_succ_apply'] at h
    have hsub : A \ {x | ∀ i < n+1, T^[i] x ∉ D} ⊆
        (A \ {x | ∀ i < n, T^[i] x ∉ D}) ∪ (A ∩ T^[n] ⁻¹' D) := by
      rintro x ⟨hx,hx'⟩
      by_cases hD : T^[n] x ∈ D
      · exact Or.inr ⟨hx,hD⟩
      · refine Or.inl ⟨hx,fun h => hx' (fun i hi => ?_)⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
        · exact hD
        · exact h i hlt
    have hle : μ.real (A ∩ T^[n] ⁻¹' D) ≤ μ.real (T^[n] '' A ∩ D) := by
      apply le_trans (measureReal_mono (show A ∩ T^[n] ⁻¹' D ⊆ T^[n] ⁻¹' (T^[n] '' A ∩ D)
        from fun x hx => ⟨mem_image_of_mem _ hx.1,hx.2⟩))
      exact ENNReal.toReal_mono (measure_ne_top _ _) ((ht.iterate n).measure_preimage_le _)
    linarith [ih hii, (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)]

/-- Failure of prediction for one event forces small mass on every measurable
set where a sufficiently high iterate is injective. -/
theorem small_branches (ht : Ergodic T μ)
    (hp : ¬ ∀ C, MeasurableSet C → ∃ B, MeasurableSet B ∧ C =ᵐ[μ] T ⁻¹' B)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A, MeasurableSet A → InjOn T^[n] A → μ.real A ≤ ε := by
  push Not at hp
  obtain ⟨C,hc,hp⟩ := hp
  obtain ⟨D,hd,hd',hg⟩ := (predict_or_expand ht.toMeasurePreserving hc).resolve_left
    (fun ⟨B,hb,h⟩ => hp B hb h)
  obtain ⟨n,hn⟩ := first_hit ht hd hd' (half_pos he)
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (ε/2))
  filter_upwards [eventually_ge_atTop (k*n)] with N hN
  intro A ha hi
  by_contra! he'
  have h (j : ℕ) (hj : j ≤ k) :
      ε + j * (ε/2) ≤ μ.real (T^[j*n] '' A) := by
    induction j with
    | zero => simpa using he'.le
    | succ j ih =>
      have hle : (j+1)*n ≤ N := (Nat.mul_le_mul_right _ hj).trans hN
      rw [Nat.succ_mul, Nat.add_comm (j*n) n] at hle ⊢
      have hi' : InjOn T^[n] (T^[j*n] '' A) := by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
        rw [earlier hi hle hx hy (by simpa only [iterate_add_apply] using hxy)]
      have hm := ha.image_of_measurable_injOn (ht.measurable.iterate (j*n))
        (earlier hi (by omega : j*n ≤ N))
      have h := hit_gain ht.toMeasurePreserving hg hm n hi'
      simp only [image_image, ← iterate_add_apply] at h
      have hsub : T^[j*n] '' A ⊆ (T^[j*n] '' A \ {x | ∀ i < n, T^[i] x ∉ D}) ∪
          {x | ∀ i < n, T^[i] x ∉ D} := by grind
      push_cast
      linarith [show 0 ≤ (j : ℝ) * (ε/2) by positivity, ih (by omega), (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)]
  have h1 := (h k le_rfl).trans (measureReal_mono (subset_univ _))
  rw [probReal_univ] at h1
  linarith [(div_lt_iff₀ (half_pos he)).mp hk]
end SignedPowerCriterionEquidistributionPositiveEntropy
