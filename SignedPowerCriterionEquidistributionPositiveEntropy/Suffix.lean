/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Unpredictable
public import SignedPowerCriterionEquidistributionPositiveEntropy.MaxAtom

/-!
# The finite sample of reversed digits

The law of a length N cylinder index is sampled as a p-adic integer.
Every prediction using a low residue then becomes a prediction from
later digits of the circle orbit.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


local notation "𝕋" => AddCircle (1 : ℝ)
variable {p : ℕ} [hp : Fact p.Prime] {μ : ProbabilityMeasure 𝕋}

/-- First N digits as an index in the finite alphabet of all cylinders. -/
def cylinderIndex (p : ℕ) [Fact p.Prime] (N : ℕ) (z : 𝕋) : Fin (p^N) :=
  ⟨digitIndex p N z, index_lt N z⟩

theorem cylinder_fiber (N : ℕ) (i : Fin (p^N)) :
    MeasurableSet (cylinderIndex p N ⁻¹' {i}) := by
  have he : cylinderIndex p N ⁻¹' {i} = digitIndex p N ⁻¹' {i.val} := by
    ext
    simp [Fin.ext_iff,cylinderIndex]
  rw [he]
  exact index_measurable _ _ (measurableSet_singleton _)

theorem suffix_chance (hm : Ergodic (timesMap p) μ.toMeasure)
    (he : 0 < entropyBase p (timesMap p) μ) (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ (ε : ℝ), ε * L ≤ B → ∀ N k j : ℕ, j+k+L ≤ N →
      let w := fun i => μ.toMeasure.real (cylinderIndex p N ⁻¹' {i})
      let x := fun i : Fin (p^N) => (i.val : PadicInt p)
      (∑ i, w i * (1 - goodChance w x ε k L j i)) ≤ δ := by
  have hp0 := hp.out.pos
  have hpB : 0 < (p : ℝ)^B := by positivity
  filter_upwards [unpredictable_index hm he (div_pos hδ hpB)] with L hL
  intro ε hε N k j hN w x
  refine (chance_deficit (fun i => show 0 ≤ w i from measureReal_nonneg)
    (fiber_sum _ (cylinder_fiber N)) x k L j B ε (δ / (p : ℝ)^B) hε ?_).trans
      (by rw [mul_div_cancel₀ _ hpB.ne'])
  intro u
  unfold w
  rw [fiber_event _ (cylinder_fiber N) (fun i => window (j+k) L (x i) =
    u (PadicInt.toZModPow (j+k) (x i)))]
  let n := N - (j+k+L)
  let A := {z : 𝕋 | (digitIndex p L z : ZMod (p^L)) = u (digitIndex p (j+k) ((timesMap p)^[L] z))}
  have ha : MeasurableSet A := by
    have h := (index_measurable p L).prodMk
      ((index_measurable p (j+k)).comp (hm.measurable.iterate L))
    exact h (Set.to_countable {i : ℕ × ℕ | (i.1 : ZMod (p^L)) = u i.2}).measurableSet
  have heq : {z | window (j+k) L (x (cylinderIndex p N z)) =
      u (PadicInt.toZModPow (j+k) (x (cylinderIndex p N z)))} = (timesMap p)^[n] ⁻¹' A := by
    ext z
    change window (j+k) L (digitIndex p N z : PadicInt p) =
      u (PadicInt.toZModPow (j+k) (digitIndex p N z : PadicInt p)) ↔ _
    rw [show N = n + (j+k+L) by unfold n; omega, index_window,
      show n + (j+k+L) = L+n+(j+k) by omega, index_residue, Function.iterate_add_apply]
    rfl
  rw [heq, (hm.toMeasurePreserving.iterate _).measureReal_preimage ha.nullMeasurableSet]
  exact hL _ u

end SignedPowerCriterionEquidistributionPositiveEntropy
