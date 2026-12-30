/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Definitions
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# The binary source for the circle obstruction

Strictly shift-invariant events belong to the tail sigma algebra. Finite prefix
probabilities give an exponential upper bound for all atoms of the block partition.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open ProbabilityTheory

local notation "Ω" => ℕ → Fin 2
local notation "shift" => fun x : Ω => fun i : ℕ => x (i+1)
variable (ν : Measure (Fin 2)) [IsProbabilityMeasure ν]
local notation "ℙᵦ" => Measure.infinitePi (fun _ : ℕ => ν)

theorem binary_shift_ergodic : Ergodic shift ℙᵦ := by
  refine Ergodic.of_preimage_eq ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => ν) Nat.succ_injective⟩ ?_
  intro s hs hinv
  let A (i : ℕ) := MeasurableSpace.comap (fun x : Ω => x i) inferInstance
  have hA : ∀ i, A i ≤ (inferInstance : MeasurableSpace Ω) := fun i => (measurable_pi_apply i).comap_le
  have hind : iIndep A ℙᵦ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) (by fun_prop)
  have htail : MeasurableSet[limsup A atTop] s := by
    rw [limsup_eq_iInf_iSup_of_nat', MeasurableSpace.measurableSet_iInf]
    intro n
    have hpre (k : ℕ) : (fun x : Ω => fun i => x (i+k)) ⁻¹' s = s := by
      induction k with
      | zero => exact Set.preimage_id
      | succ k ih =>
        change (shift) ⁻¹' ((fun x : Ω => fun i => x (i+k)) ⁻¹' s) = s
        rw [ih, hinv]
    have hm : @Measurable Ω Ω (⨆ i, A (i+n)) _ (fun x : Ω => fun i => x (i+n)) := by
      rw [measurable_iff_comap_le]
      change (⨆ i, A i).comap _ ≤ _
      rw [MeasurableSpace.comap_iSup]
      apply iSup_le
      intro i
      unfold A
      rw [MeasurableSpace.comap_comp]
      exact le_iSup (fun i => A (i+n)) i
    exact hpre n ▸ hm hs
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ_iff_measure_eq hs.nullMeasurableSet,
    measure_univ]
  exact measure_zero_or_one_of_measurableSet_limsup_atTop hA hind htail

theorem prefix_prob {n : ℕ} (w : Fin n → Fin 2) :
    (ℙᵦ).real {x : Ω | (fun i : Fin n => x i.val) = w} = ∏ i, ν.real {w i} := by
  have hm : Measurable (fun x : Ω => fun i : Fin n => x i.val) := by fun_prop
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν)
    (Fin.val_injective (n := n))
  have h' := congrArg (fun μ : Measure (Fin n → Fin 2) => μ {w}) h
  simp only [Measure.map_apply hm (measurableSet_singleton _), Measure.infinitePi_eq_pi,
    Measure.pi_singleton] at h'
  simpa only [measureReal_def, ENNReal.toReal_prod] using! congrArg ENNReal.toReal h'

theorem prefix_bound {a : ℝ} (ha : ∀ b, ν.real {b} ≤ a)
    {n : ℕ} (w : Fin n → Fin 2) :
    (ℙᵦ).real {x : Ω | (fun i : Fin n => x i.val) = w} ≤ a ^ n := by
  rw [prefix_prob]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => measureReal_nonneg (μ := ν) (s := {w i})) (fun i _ => ha (w i))

theorem ae_has_zero {a : ℝ} (ha : ∀ b, ν.real {b} ≤ a) (hlt : a < 1) :
    ∀ᵐ x ∂ℙᵦ, ∃ i, x i = 0 := by
  rw [ae_iff]
  let s := {x : Ω | ¬ ∃ i, x i = 0}
  have h : (ℙᵦ).real s ≤ 0 := by
    apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
      (measureReal_nonneg.trans (ha 0)) hlt)
    refine Eventually.of_forall fun n => le_trans (measureReal_mono ?_)
      (prefix_bound ν ha (fun _ : Fin n => 1))
    intro x hx
    funext i
    have hn : x i.val ≠ 0 := fun h => hx ⟨i.val,h⟩
    exact (show ∀ b : Fin 2, b ≠ 0 → b = 1 by decide) _ hn
  exact (measureReal_eq_zero_iff (measure_ne_top ℙᵦ s)).mp (le_antisymm h measureReal_nonneg)

end SignedPowerCriterionEquidistributionPositiveEntropy
