/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.CellCost
public import SignedPowerCriterionEquidistributionPositiveEntropy.Run

/-!
# A polynomial test for internal word costs

Average all complete starts in the final T digits. The lower bound from
periodic closure controls every cell, including the values at grid
boundaries. Approximation preserves the integral of the minorant.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Submodule

variable {p d : ℕ} [hp : Fact p.Prime]

theorem window_cell (j k T : ℕ) (y : PadicInt p) :
    ∃ t ∈ Set.Ico (((window (j+k) T y).val : ℝ) / (p^T : ℕ))
      (((window (j+k) T y).val + 1 : ℝ) / (p^T : ℕ)),
      ZMod.toAddCircle (window j (k+T) y) = (t : UnitAddCircle) := by
  rw [window_tail, ZMod.toAddCircle_apply, ← AddCircle.coe_add]
  refine ⟨_, ?_, rfl⟩
  have h : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  constructor
  · exact le_add_of_nonneg_left (by positivity)
  · rw [add_div, add_comm]
    apply add_lt_add_right
    have ht : ((window j k y).val : ℝ) < (p : ℝ)^k := by exact_mod_cast ZMod.val_lt _
    rw [Nat.cast_pow, pow_add, ← div_div]
    exact div_lt_div_of_pos_right ((div_lt_one (by positivity)).mpr ht) (by positivity)

theorem cell_polynomial (hd : 1 ≤ d) {W : Set (Fin d → Fin p)} (hw : W.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ T : ℕ, d ≤ T ∧ ∃ g ∈ span ℂ (Set.range (@fourier (1 : ℝ))),
      (∀ z, minCycleCost p W - 2*ε ≤ (g z).re) ∧
      uniformCost p W - 2*ε ≤ (∫ z, g z ∂circleLebesgue.toMeasure).re ∧
      ∀ (j k : ℕ) (y : PadicInt p),
        (g (ZMod.toAddCircle (window j (k+T) y))).re ≤ cellCost W T (window (j+k) T y) + ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (((p : ℝ)^(d-1) - 1) / ε)
  let T := n+d
  have hT : d ≤ T := by unfold T; omega
  have ht : T+1-d = n+1 := by unfold T; omega
  have hm (a : ZMod (p^T)) : minCycleCost p W - ε ≤ cellCost W T a := by
    refine le_trans (sub_le_sub_left ?_ _) (cell_lower hd W hT a)
    rw [ht, div_le_iff₀ (by positivity)]
    push_cast
    linarith [(div_lt_iff₀ hε).mp hn]
  obtain ⟨f,hf,hcell,hint⟩ := grid_minorant (cellCost W T) hm (cell_average W hT) hε hε'
  let F : C(UnitAddCircle, ℂ) := ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  obtain ⟨g,hg,he,hg'⟩ := approximate_same_mean F hε
  have hclose (z) : |f z - (g z).re| ≤ ε := by
    have h := hg' z
    rw [dist_eq_norm] at h
    simpa only [Complex.sub_re, F, ContinuousMap.coe_mk, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (F z - g z)).trans h.le
  refine ⟨T,hT,g,hg,?_,?_,?_⟩
  · intro z
    linarith [hf z, (abs_le.mp (hclose z)).2]
  · rw [he, show (∫ z, F z ∂circleLebesgue.toMeasure) =
        ↑(∫ z, f z ∂circleLebesgue.toMeasure) from integral_complex_ofReal, Complex.ofReal_re]
    nlinarith [uniformCost_lt_one hw, cycle_nonneg W]
  · intro j k y
    obtain ⟨t,ht',he'⟩ := window_cell j k T y
    rw [he']
    linarith [hcell _ _ ht', (abs_le.mp (hclose t)).1]

end SignedPowerCriterionEquidistributionPositiveEntropy
