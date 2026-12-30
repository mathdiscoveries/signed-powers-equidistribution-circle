/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Frequency
public import SignedPowerCriterionEquidistributionPositiveEntropy.Periodic
public import SignedPowerCriterionEquidistributionPositiveEntropy.Grid

/-!
# Grid values from internal words

Each residue modulo p^T supplies the T digits for one circle cell.
The mean of the internal costs is the uniform word cost, by the Haar
law of each word at each allowed start.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset ProbabilityTheory
variable {p d T : ℕ} [hp : Fact p.Prime]

theorem residue_average (T : ℕ) (f : PadicInt p → ℝ)
    (hf : ∀ x y, PadicInt.toZModPow T x = PadicInt.toZModPow T y → f x = f y)
    [MeasurableSpace (PadicInt p)] [BorelSpace (PadicInt p)]
    (μ : Measure (PadicInt p)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    ∑ a : ZMod (p^T), f a.val = (p : ℝ)^T * ∫ x, f x ∂μ := by
  let S := fun a => {x : PadicInt p | PadicInt.toZModPow T x = a}
  have hm (a) : MeasurableSet (S a) := by
    unfold S
    rw [residue_closedBall]
    exact Metric.isClosed_closedBall.measurableSet
  have he : f = fun x => ∑ a : ZMod (p^T), (S a).indicator (fun _ => f a.val) x := by
    funext x
    simp [S, Set.indicator]
    exact hf _ _ (by simp)
  conv => rhs; arg 2; arg 2; rw [he]
  rw [integral_finsetSum _ (fun a _ => (integrable_const _).indicator (hm a)), mul_sum]
  apply sum_congr rfl
  intro a _
  rw [integral_indicator (hm a), setIntegral_const, smul_eq_mul, Measure.real,
    show μ (S a) = _ from residue_mass μ T a, ENNReal.toReal_ofReal (by positivity),
    ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero T (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_mul]

theorem cell_sum (W : Set (Fin d → Fin p)) {j : ℕ} (hj : j+d ≤ T) :
    ∑ a : ZMod (p^T), (if (fun i : Fin d => digit p a.val (j+i.val)) ∉ W
      then (1 : ℝ) else 0) = (p : ℝ)^T * uniformCost p W := by
  borelize (PadicInt p)
  let μ : Measure (PadicInt p) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  let Y := fun (x : PadicInt p) (i : Fin d) => digit p x (j+i.val)
  have hm : Nat.Coprime 1 p := Nat.coprime_one_left _
  have hY : Measurable Y := Measurable.of_eval fun i => by
    simpa [Y] using measured_digit (p := p) hm (j+i.val)
  have hmap : μ.map Y = uniformOn Set.univ := by simpa [Y] using word_law μ hm j d
  have hW : MeasurableSet W := W.toFinite.measurableSet
  let f : PadicInt p → ℝ := ((Y ⁻¹' W)ᶜ).indicator 1
  have hf (x y : PadicInt p) (h : PadicInt.toZModPow T x = PadicInt.toZModPow T y) : f x = f y := by
    have hxy : Y x = Y y := funext fun i => digit_congr h _ (by omega)
    simp [f, Set.indicator, hxy]
  have hi : (∫ x, f x ∂μ) = uniformCost p W := by
    unfold f
    rw [integral_indicator_one (hY hW).compl, probReal_compl_eq_one_sub (hY hW),
      Measure.real, ← Measure.map_apply hY hW, hmap, uniformOn_univ, Measure.count_apply_finite W W.toFinite]
    rw [uniformCost, Set.ncard_eq_toFinset_card W W.toFinite]
    simp [ENNReal.toReal_div]
  rw [← hi, ← residue_average T f hf μ]
  simp [f, Y, Set.indicator]

/-- Mean cost of the complete length-d words in a T-digit cell, counted
with overlap and without wrapping across the boundary. -/
def cellCost (W : Set (Fin d → Fin p)) (T : ℕ) (a : ZMod (p^T)) : ℝ :=
  (∑ j ∈ range (T+1-d), if (fun i : Fin d => digit p a.val (j+i.val)) ∉ W
    then (1 : ℝ) else 0) / (T+1-d : ℕ)

theorem cell_average (W : Set (Fin d → Fin p)) (hT : d ≤ T) :
    ∑ a : ZMod (p^T), cellCost W T a = ↑(p^T : ℕ) * uniformCost p W := by
  have h : 0 < T+1-d := by omega
  unfold cellCost
  rw [← sum_div, sum_comm, Nat.cast_pow]
  rw [sum_congr rfl (g := fun _ => (p : ℝ)^T * uniformCost p W)
    (fun j hj => cell_sum W (by rw [mem_range] at hj; omega : j+d ≤ T))]
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

theorem cell_lower (hd : 1 ≤ d) (W : Set (Fin d → Fin p)) (hT : d ≤ T)
    (a : ZMod (p^T)) :
    minCycleCost p W - ((p : ℝ)^(d-1) - 1) / ↑(T+1-d : ℕ) ≤ cellCost W T a := by
  simpa only [cellCost, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] using
    internal_average hd W (digit p a.val) hT

end SignedPowerCriterionEquidistributionPositiveEntropy
