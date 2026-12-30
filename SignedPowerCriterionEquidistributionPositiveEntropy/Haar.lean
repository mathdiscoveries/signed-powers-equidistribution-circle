/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Dimension
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Dimension of the ambient space

A translation invariant probability measure on the p-adic integers assigns
mass p⁻ⁿ to each residue class at level n. The discreteness of the norm
lets us bound the mass of any subset by its diameter.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory Metric
open scoped Classical ENNReal Topology


open scoped NNReal
variable {p : ℕ} [hp : Fact p.Prime]

theorem residue_closedBall (n : ℕ) (a : ZMod (p ^ n)) :
    {x : PadicInt p | PadicInt.toZModPow n x = a} =
      Metric.closedBall (a.val : PadicInt p) ((p : ℝ) ^ (-(n : ℤ))) := by
  ext x
  rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm,
    PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast, ZMod.natCast_zmod_val]

section
variable [MeasurableSpace (PadicInt p)] [BorelSpace (PadicInt p)]
variable (μ : Measure (PadicInt p)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

theorem residue_mass (n : ℕ) (a : ZMod (p ^ n)) :
    μ {x : PadicInt p | PadicInt.toZModPow n x = a} =
      ENNReal.ofReal ((p : ℝ)⁻¹ ^ n) := by
  let V := fun b : ZMod (p ^ n) => {x : PadicInt p | PadicInt.toZModPow n x = b}
  have hV (b) : MeasurableSet (V b) := by
    unfold V
    rw [residue_closedBall]
    exact Metric.isClosed_closedBall.measurableSet
  have ht (b : ZMod (p ^ n)) : μ (V b) = μ (V a) := by
    rw [← measure_preimage_add μ ((a.val : PadicInt p) - b.val) (V a)]
    congr 1
    ext x
    simp [V, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  have hd : Pairwise (Function.onFun Disjoint V) := by
    intro b c h
    exact Set.disjoint_left.mpr fun _ hb hc => h (Eq.trans (Eq.symm hb) hc)
  have hu : (⋃ b, V b) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨_, rfl⟩
  have he := measure_iUnion hd hV (μ := μ)
  simp only [hu, measure_univ, tsum_fintype, ht, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul] at he
  change μ (V a) = _
  rw [inv_pow, ← Nat.cast_pow, ENNReal.ofReal_inv_of_pos (by exact_mod_cast pow_pos hp.out.pos n), ENNReal.ofReal_natCast]
  exact ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans he.symm)

theorem mass_le_ediam (s : Set (PadicInt p)) : μ s ≤ ediam s := by
  obtain rfl | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp
  by_contra! h
  have hstep (n : ℕ) : μ s ≤ ENNReal.ofReal ((p : ℝ)⁻¹ ^ n) := by
    induction n with
    | zero => simpa using (prob_le_one : μ s ≤ 1)
    | succ n ih =>
      rw [← residue_mass μ _ (PadicInt.toZModPow (n+1) x)]
      apply measure_mono
      intro y hy
      have hxy := (edist_le_ediam_of_mem hy hx).trans_lt (h.trans_le ih)
      rw [edist_dist] at hxy
      have hxy := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hxy
      rw [dist_eq_norm,
        inv_pow, ← zpow_natCast, ← zpow_neg, PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one,
        show -(n : ℤ) - 1 = -↑(n + 1 : ℕ) by omega, PadicInt.norm_le_pow_iff_mem_span_pow,
        ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hxy
      exact hxy
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have ht := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hp1))
  have := ge_of_tendsto ht (Eventually.of_forall hstep)
  rw [ENNReal.ofReal_zero] at this
  exact (not_lt_of_ge (this.trans bot_le)) h

end

theorem full_dimH : dimH (Set.univ : Set (PadicInt p)) = 1 := by
  refine le_antisymm ((dimH_le_packing _).trans (packing_le_one _)) ?_
  borelize (PadicInt p)
  let μ : Measure (PadicInt p) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  have h := Measure.le_hausdorffMeasure 1 μ 1 zero_lt_one fun s _ => by
    rw [ENNReal.rpow_one]
    exact mass_le_ediam μ s
  have h' := h Set.univ
  rw [measure_univ] at h'
  simpa using le_dimH_of_hausdorffMeasure_ne_zero (d := (1 : ℝ≥0))
    (s := (Set.univ : Set (PadicInt p))) (by simpa using (zero_lt_one.trans_le h').ne')

theorem full_packing : packingDim (Set.univ : Set (PadicInt p)) = 1 :=
  le_antisymm (packing_le_one _) (full_dimH.symm.le.trans (dimH_le_packing _))

end SignedPowerCriterionEquidistributionPositiveEntropy
