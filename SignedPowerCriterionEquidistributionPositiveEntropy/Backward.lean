/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Predictor
public import SignedPowerCriterionEquidistributionPositiveEntropy.RareCode

/-!
# Recovering an observation block backwards

The code stores the final lookahead and the list of exceptional observations.
Each correction includes the leading digit needed to update the lookahead.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Function
local notation "𝕋" => AddCircle (1 : ℝ)
variable {p k : ℕ} [hp : Fact p.Prime] {μ : Measure 𝕋} [IsProbabilityMeasure μ]

private theorem index_back {j : ℕ} {x y : 𝕋}
    (h : digitIndex p j (timesMap p x) = digitIndex p j (timesMap p y))
    (he : digitIndex p 1 x = digitIndex p 1 y) : digitIndex p j x = digitIndex p j y := by
  have hj : digitIndex p (1+j) x = digitIndex p (1+j) y := by
    rw [index_add, index_add, he, Function.iterate_one, h]
  have hd (z) : digitIndex p (1+j) z / p = digitIndex p j z := by
    rw [Nat.add_comm, index_add, pow_one, Nat.add_comm (p * _),
      Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt
        (by simpa using index_lt (p := p) 1 ((timesMap p)^[j] z)), zero_add]
  rw [← hd x, ← hd y, hj]

private theorem recover {α : Type} (a : 𝕋 → α) (ha : ∀ x y, a x = a y →
    digitIndex p 1 x = digitIndex p 1 y) (j : ℕ) (u : ℕ → α)
    (err : 𝕋 → Option α)
    (he : ∀ x, err x = if a x = u (digitIndex p j (timesMap p x)) then none else some (a x))
    {N : ℕ} {x y : 𝕋} (h : digitIndex p j ((timesMap p)^[N] x) =
      digitIndex p j ((timesMap p)^[N] y))
    (hc : ∀ i < N, err ((timesMap p)^[i] x) = err ((timesMap p)^[i] y)) :
    ∀ i < N, a ((timesMap p)^[i] x) = a ((timesMap p)^[i] y) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply'] at h
    have hn := hc n (by omega)
    rw [he,he,h] at hn
    have he' : a ((timesMap p)^[n] x) = a ((timesMap p)^[n] y) := by
      split at hn <;> split at hn <;> simp_all only [Option.some.injEq, reduceCtorEq]
    intro i hi
    by_cases hin : i = n
    · exact hin.symm ▸ he'
    exact ih (index_back h (ha _ _ he')) (fun l hl => hc l (by omega)) i (by omega)

theorem compress_observation (hm : MeasurePreserving (timesMap p) μ μ)
    (ht : ∀ C, MeasurableSet C → ∃ B, MeasurableSet B ∧ C =ᵐ[μ] timesMap p ⁻¹' B)
    (f : 𝕋 → Fin k) (hf : Measurable f) {η t : ℝ} (hη : 0 < η)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    ∃ C : ℝ, ∀ N : ℕ, (∑ w : Fin N → Fin k,
      let b := μ.real {z | (fun i : Fin N => f ((timesMap p)^[i.val] z)) = w};
      -(b * Real.logb p b)) ≤ C + N *
        (-Real.logb p (1-t) + η * -Real.logb p (t / Fintype.card (Fin k × Fin p))) := by
  let d (z : 𝕋) : Fin p := ⟨digitIndex p 1 z, by simpa using index_lt (p := p) 1 z⟩
  have hd : Measurable d := by
    have hh := (measurable_of_countable (fun i : ℕ => if h : i < p then (⟨i,h⟩ : Fin (p)) else d 0)).comp (index_measurable p 1)
    convert hh using 1
    funext x
    have h : digitIndex p 1 x < p := by simpa using index_lt (p := p) 1 x
    simp [d,h]
  let a (z : 𝕋) := (f z, d z)
  have ha : Measurable a := hf.prodMk hd
  have hae (x y) (h : a x = a y) : digitIndex p 1 x = digitIndex p 1 y :=
    congrArg (fun c => (c.2 : Fin p).val) h
  let : Nonempty (Fin k × Fin p) := ⟨a 0⟩
  obtain ⟨j,u,hu⟩ := finite_predictor a (fun b => ha (measurableSet_singleton b)) ht hη
  let b (z : 𝕋) := u (digitIndex p j (timesMap p z))
  have hb : Measurable b :=
    (measurable_of_countable u).comp ((index_measurable p j).comp hm.measurable)
  let err (z : 𝕋) := if a z = b z then none else some (a z)
  have he (z) : err z ≠ none ↔ a z ≠ b z := by simp [err]
  have hme : MeasurableSet {z | a z ≠ b z} := (measurableSet_eq_fun ha hb).compl
  have hem (c) : MeasurableSet {z | err z = c} := by
    cases c with
    | none => simpa [err] using measurableSet_eq_fun ha hb
    | some v =>
      have heq : {z | err z = some v} = {z | a z ≠ b z} ∩ a ⁻¹' {v} := by
        ext z
        by_cases h : a z = b z <;> simp [err,h]
      rw [heq]
      exact hme.inter (ha (measurableSet_singleton v))
  refine ⟨Real.logb p (Fintype.card (Fin (p^j))), fun N => ?_⟩
  let e (z : 𝕋) : Fin (p^j) := ⟨digitIndex p j z, index_lt j z⟩
  have hme' : Measurable e := by
    have hh := (measurable_of_countable (fun i : ℕ => if h : i < p^j then (⟨i,h⟩ : Fin (p^j)) else e 0)).comp (index_measurable p j)
    convert hh using 1
    funext x
    have h : digitIndex p j x < p^j := by simpa using index_lt (p := p) j x
    simp [e,h]
  let Y (z : 𝕋) := (e ((timesMap p)^[N] z), fun i : Fin N => err ((timesMap p)^[i.val] z))
  have hy (c) : MeasurableSet (Y ⁻¹' {c}) := by
    have hye : Y ⁻¹' {c} = (e ∘ (timesMap p)^[N]) ⁻¹' {c.1} ∩
        ⋂ i : Fin N, (timesMap p)^[i.val] ⁻¹' {z | err z = c.2 i} := by
      ext x
      simp [Y, Prod.ext_iff, funext_iff]
    rw [hye]
    exact ((hme'.comp (hm.measurable.iterate _)) (measurableSet_singleton _)).inter
      (MeasurableSet.iInter fun i => (hm.measurable.iterate _) (hem _))
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  let : Nonempty (Fin (p^j)) := ⟨e 0⟩
  refine rare_code hp' ht₀ ht₁ Y hy (fun z (i : Fin N) => f ((timesMap p)^[i.val] z)) ?_ ?_
  · intro x y h
    have hr := recover a hae j u err (fun z => by by_cases h : a z = b z <;> simp [err,h,show (u (digitIndex p j (timesMap p z))) = b z from rfl]) (N := N) (x := x) (y := y)
      (congrArg (fun c => (c.1 : Fin (p^j)).val) h)
      (fun i hi => congrArg (fun c => c.2 ⟨i,hi⟩) h)
    exact funext fun i => congrArg Prod.fst (hr i i.isLt)
  · intro i
    simp only [Y, he]
    rw [show {z | a ((timesMap p)^[i.val] z) ≠ b ((timesMap p)^[i.val] z)} =
      (timesMap p)^[i.val] ⁻¹' {z | a z ≠ b z} from rfl,
      (hm.iterate _).measureReal_preimage hme.nullMeasurableSet]
    exact hu

end SignedPowerCriterionEquidistributionPositiveEntropy
