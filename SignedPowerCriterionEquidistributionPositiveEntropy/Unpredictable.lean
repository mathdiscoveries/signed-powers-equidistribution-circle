/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Backward

/-!
# Long blocks have low prediction probability

The entropy definition and the finite code exclude complete prediction
by the image. The return estimate then applies to every graph of a
predictor of a block from its suffix.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


local notation "𝕋" => AddCircle (1 : ℝ)
variable {p : ℕ} [hp : Fact p.Prime] {μ : ProbabilityMeasure 𝕋}

omit hp in
private theorem small_rate (b r : ℝ) (hr : 0 < r) :
    ∃ t η : ℝ, 0 < t ∧ t < 1 ∧ 0 < η ∧
      -Real.logb p (1-t) + η * -Real.logb p (t/b) < r := by
  have h : ContinuousAt (fun t : ℝ => -Real.logb p (1-t)) 0 :=
    ((continuousAt_const.sub continuousAt_id).logb (by norm_num : (1:ℝ) - 0 ≠ 0)).neg
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, -Real.logb p (1-t) < r :=
    (h.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa))
  obtain ⟨t,ht,ht',ht''⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and he)).exists
  have hc : ContinuousAt (fun η : ℝ => -Real.logb p (1-t) + η * -Real.logb p (t/b)) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have he' := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
    (gt_mem_nhds (show -Real.logb p (1-t) + 0 * -Real.logb p (t/b) < r by simpa using ht''))
  obtain ⟨η,hη,hη'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and he').exists
  exact ⟨t,η,ht,ht',hη,hη'⟩

theorem not_predictable (hm : MeasurePreserving (timesMap p) μ.toMeasure μ.toMeasure)
    (he : 0 < entropyBase p (timesMap p) μ) :
    ¬ ∀ C, MeasurableSet C → ∃ B, MeasurableSet B ∧ C =ᵐ[μ.toMeasure] timesMap p ⁻¹' B := by
  intro ht
  unfold entropyBase at he
  obtain ⟨k,hk⟩ := lt_iSup_iff.mp he
  obtain ⟨f,hf⟩ := lt_iSup_iff.mp hk
  obtain ⟨hf,h⟩ := lt_iSup_iff.mp hf
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hpos : 0 < (r : ℝ) := ENNReal.coe_pos.mp hr
  obtain ⟨t,η,ht₀,ht₁,hη,hs⟩ := small_rate (p := p) (Fintype.card (Fin k × Fin p)) r hpos
  obtain ⟨C,hC⟩ := compress_observation hm ht f hf hη ht₀ ht₁
  obtain ⟨n,hn⟩ := exists_nat_gt (C / ((r : ℝ) -
    (-Real.logb p (1-t) + η * -Real.logb p (t / Fintype.card (Fin k × Fin p)))))
  apply hr'.not_ge
  refine iInf_le_of_le n ?_
  rw [← show ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞) by simp]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  have h' := hC (n+1)
  rw [Nat.cast_add, Nat.cast_one] at h'
  exact h'.trans (by linarith [(div_lt_iff₀ (sub_pos.mpr hs)).mp hn])

theorem unpredictable_index (hm : Ergodic (timesMap p) μ.toMeasure)
    (he : 0 < entropyBase p (timesMap p) μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ (j : ℕ) (g : ZMod (p^j) → ZMod (p^L)),
      μ.toMeasure.real {z | (digitIndex p L z : ZMod (p^L)) =
        g (digitIndex p j ((timesMap p)^[L] z))} ≤ η := by
  filter_upwards [small_branches hm (not_predictable hm.toMeasurePreserving he) hη] with L hL
  intro j g
  let F (z : 𝕋) := (digitIndex p L z, digitIndex p j ((timesMap p)^[L] z))
  have hF : Measurable F :=
    (index_measurable p L).prodMk ((index_measurable p j).comp (hm.measurable.iterate L))
  apply hL
  · exact hF (Set.to_countable {i : ℕ × ℕ | (i.1 : ZMod (p^L)) = g i.2}).measurableSet
  intro x hx y hy h
  simp only [Set.mem_ofPred_eq,h] at hx hy
  have hh := congrArg ZMod.val (hx.trans hy.symm)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (index_lt _ _),
    Nat.mod_eq_of_lt (index_lt _ _)] at hh
  exact index_inj hh h

end SignedPowerCriterionEquidistributionPositiveEntropy
