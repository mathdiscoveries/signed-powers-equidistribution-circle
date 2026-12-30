/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Prefix
public import Mathlib.Probability.StrongLaw

/-!
# Laws of blocks of digits

For a fixed unit multiplier we deduce independence of digits from the
prefix law. Restrictions to disjoint intervals give independent words.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open ProbabilityTheory
variable {p m : ℕ} [hp : Fact p.Prime]
variable [MeasurableSpace (PadicInt p)] [BorelSpace (PadicInt p)]
variable (μ : Measure (PadicInt p)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

theorem measured_digit (hm : Nat.Coprime m p) (i : ℕ) :
    Measurable (fun x : PadicInt p => digit p (m * x) i) :=
  (measurable_pi_apply (⟨i, Nat.lt_succ_self i⟩ : Fin (i+1))).comp (prefix_measurable hm _)

theorem digit_law (hm : Nat.Coprime m p) (i : ℕ) :
    μ.map (fun x => digit p (m * x) i) = uniformOn Set.univ := by
  let ν := fun _ : Fin (i+1) => (uniformOn Set.univ : Measure (Fin p))
  have : ∀ j, IsProbabilityMeasure (ν j) :=
    fun _ => isProbabilityMeasure_uniformOn (Set.finite_univ) Set.univ_nonempty
  have h := (measurePreserving_eval ν ⟨i, Nat.lt_succ_self i⟩).map_eq
  unfold ν at h
  rw [← prefix_law μ hm, Measure.map_map (measurable_pi_apply _) (prefix_measurable hm _)] at h
  exact h

theorem independent_digits (hm : Nat.Coprime m p) :
    iIndepFun (fun (i : ℕ) (x : PadicInt p) => digit p (m * x) i) μ := by
  apply iIndepFun_iff_finset.mpr
  intro s
  let n := s.sup id + 1
  let j : s → Fin n := fun i => ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hj : Function.Injective j := fun a b hab => Subtype.ext (congrArg Fin.val hab)
  have hi : iIndepFun (fun (i : Fin n) (x : PadicInt p) => digit p (m * x) i.val) μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (μ := μ)
      (f := fun (i : Fin n) (x : PadicInt p) => digit p (m * x) i.val) (fun i => (measured_digit hm i.val).aemeasurable)).mpr
    simp only [digit_law μ hm, prefix_law μ hm]
  exact hi.precomp (g := j) hj

theorem word_law (hm : Nat.Coprime m p) (j d : ℕ) :
    μ.map (fun x (i : Fin d) => digit p (m * x) (j + i.val)) = uniformOn Set.univ := by
  have hi := (independent_digits μ hm).precomp
    (show Function.Injective (fun i : Fin d => j + i.val) from
      fun _ _ h => Fin.ext (Nat.add_left_cancel h))
  rw [hi.map_fun_eq_pi_map (fun i => (measured_digit hm _).aemeasurable)]
  simp only [digit_law μ hm, ← uniformOn_pi]
  simp

theorem independent_words (hm : Nat.Coprime m p) {j k d : ℕ} (h : j + d ≤ k) :
    IndepFun (fun x (i : Fin d) => digit p (m * x) (j + i.val))
      (fun x (i : Fin d) => digit p (m * x) (k + i.val)) μ := by
  have hd : Disjoint (Set.Ico j (j+d)) (Set.Ico k (k+d)) := by
    refine Set.disjoint_left.mpr fun i hi hi' => ?_
    exact hi.2.not_ge (h.trans hi'.1)
  have hi := (independent_digits μ hm).indepFun_set _ _ hd (measured_digit hm)
  let g (a : ℕ) (w : Set.Ico a (a+d) → Fin p) (i : Fin d) :=
    w ⟨a + i.val, Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  exact hi.comp (measurable_of_finite (g j)) (measurable_of_finite (g k))

end SignedPowerCriterionEquidistributionPositiveEntropy
