/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Dilution

/-!
# Dimension lower bounds with the zero word

Every positive rational density below the budget ratio is realized
by a quadratic schedule. The decoder carries a full-dimensional set
of good inputs back from the set satisfying all the visit constraints.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Metric

variable {p d : ℕ} [hp : Fact p.Prime] {M : Set ℕ}
  {W : Set (Fin d → Fin p)} {δ : ℝ}

theorem rational_lower (hu : ∀ m ∈ M, Nat.Coprime m p) (hd : 1 ≤ d)
    (hW : W ≠ Set.univ) (hw : (fun _ => 0) ∈ W)
    {k L : ℕ} (hk : 0 < k) (hL : k ≤ L) (hr : (k : ℝ)*uniformCost p W < L*δ) :
    ENNReal.ofReal ((k : ℝ)/L) ≤ dimH (visitsAll p M W δ) := by
  borelize (PadicInt p)
  let μ : Measure (PadicInt p) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  have hk' : (0 : ℝ) < k := by positivity
  obtain ⟨V, hv, hv'⟩ := exists_between ((lt_div_iff₀' hk').mpr hr)
  obtain ⟨σ, hs, hb, hpos, hgap⟩ := quadratic_schedule hk hL
  obtain ⟨f, hf, hf'⟩ := prescribed_code hs (fun _ => (0 : Fin p))
  have hfix (x y : PadicInt p) (j : ℕ) (hj : j ∉ Set.range σ) :
      digit p (f x) j = digit p (f y) j := by rw [hf' x j hj, hf' y j hj]
  let A := f ⁻¹' visitsAll p M W δ
  have ha : ∀ᵐ x ∂μ, x ∈ A := by
    filter_upwards [ae_all_iff.mpr (fun m : M =>
      free_cost μ hs hf hfix (hu m m.property) hd W)] with x hx
    intro m hm
    obtain ⟨z, hz, hread⟩ := hx ⟨m, hm⟩
    exact dilute_cost hk hL hpos hgap hd hw (hf' x) hread (hz.trans_lt hv)
      ((uniformCost_pos hW).trans hv).le ((lt_div_iff₀' hk').mp hv')
  have hdec (x y : PadicInt p) (n : ℕ)
      (h : PadicInt.toZModPow (L*n) (f x) = PadicInt.toZModPow (L*n) (f y)) :
      PadicInt.toZModPow (k*n) x = PadicInt.toZModPow (k*n) y := by
    apply congr_digits
    intro i hi
    rw [← hf x i, ← hf y i, digit_congr h (σ i) (hb n i hi)]
  exact (decoder_on_dimension hk (hk.trans_le hL) f hdec A (full_of_ae μ A ha).1).trans
    (dimH_mono (Set.image_preimage_subset _ _))

theorem rational_approx {U : ℝ} (hU : 0 < U) {s : ℝ≥0∞}
    (h : ∀ k L : ℕ, 0 < k → k ≤ L → (k : ℝ)*U < L*δ → ENNReal.ofReal ((k : ℝ)/L) ≤ s) :
    ENNReal.ofReal (min 1 (δ/U)) ≤ s := by
  by_contra! hs
  have hs' : s ≠ ⊤ := ne_top_of_lt hs
  have h1 : s.toReal < min 1 (δ/U) := by
    by_contra! hle
    exact hs.not_ge ((ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal hs'))
  obtain ⟨L, hL⟩ := exists_nat_gt (min 1 (δ/U) - s.toReal)⁻¹
  have hL0 := (inv_pos.mpr (sub_pos.mpr h1)).trans hL
  obtain ⟨z, hz, hz'⟩ := exists_div_btwn h1 hL
  have hz0 : (0 : ℝ) < z := by
    simpa using (lt_div_iff₀ hL0).mp (ENNReal.toReal_nonneg.trans_lt hz)
  have hz0' : 0 < z := by exact_mod_cast hz0
  lift z to ℕ using hz0'.le
  rw [Int.cast_natCast] at hz hz'
  have hle := (div_lt_one hL0).mp (hz'.trans_le (min_le_left _ _))
  have hsub := (div_lt_div_iff₀ hL0 hU).mp (hz'.trans_le (min_le_right _ _))
  have h2 := h z L (by exact_mod_cast hz0') (by exact_mod_cast hle.le)
    (hsub.trans_eq (mul_comm _ _))
  exact (not_lt_of_ge h2) (by
    nth_rw 1 [← ENNReal.ofReal_toReal hs']
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hz)).mpr hz)

/-- For zero-word targets the matching lower estimates need no escape condition. -/
theorem zero_word_lower (hM : M.Infinite) (hu : ∀ m ∈ M, Nat.Coprime m p)
    (hd : 1 ≤ d) (hW : W ≠ Set.univ) (hw : (fun _ => 0) ∈ W) (δ : ℝ) :
    ∀ E ∈ ({visitsInf p M W δ, visitsAll p M W δ} : Set (Set (PadicInt p))),
      ENNReal.ofReal (min 1 (δ / uniformCost p W)) ≤ dimH E ∧
      ENNReal.ofReal (min 1 (δ / uniformCost p W)) ≤ packingDim E := by
  have h : ENNReal.ofReal (min 1 (δ / uniformCost p W)) ≤ dimH (visitsAll p M W δ) :=
    rational_approx (uniformCost_pos hW) (fun _ _ => rational_lower hu hd hW hw)
  intro E hE
  have he : visitsAll p M W δ ⊆ E := by
    rcases hE with rfl | hE
    · exact visits_subset hM
    · exact (Set.mem_singleton_iff.mp hE).symm.subset
  exact ⟨h.trans (dimH_mono he), h.trans ((dimH_mono he).trans (dimH_le_packing _))⟩

end SignedPowerCriterionEquidistributionPositiveEntropy
