/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Definitions
public import Mathlib.Tactic.Linarith

/-!
# Shortest signed expansions

Signed powers of exponent zero give a representation of every integer.
A shortest expansion already has no nonempty vanishing subsum. This
implements the deletion step of Section 9 before division by Dm.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p n : ℕ} {z : ℤ}

/-- A summand, with true selecting the negative sign. -/
def summand (p : ℕ) (e : ℕ) (b : Bool) : ℤ := if b then -(p : ℤ)^e else (p : ℤ)^e

theorem signed_bound (e : Fin n → ℕ) (b : Fin n → Bool)
    (h : ∑ i, summand p (e i) (b i) = z) : signedPowerWeight p z ≤ n := by
  unfold signedPowerWeight
  exact Nat.sInf_le ⟨e, b, h⟩

theorem signed_exists (p : ℕ) (z : ℤ) :
    ∃ (e : Fin (signedPowerWeight p z) → ℕ) (b : Fin (signedPowerWeight p z) → Bool),
      ∑ i, summand p (e i) (b i) = z := by
  let S := {n : ℕ | ∃ (e : Fin n → ℕ) (b : Fin n → Bool), ∑ i, summand p (e i) (b i) = z}
  have h : S.Nonempty := by
    cases z with
    | ofNat m => exact ⟨m, fun _ => 0, fun _ => false, by simp [summand]⟩
    | negSucc m => exact ⟨m+1, fun _ => 0, fun _ => true, by simp [summand, Int.negSucc_eq]⟩
  exact Nat.sInf_mem h

theorem weight_zero_iff : signedPowerWeight p z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have he := signed_exists p z
    rw [h] at he
    obtain ⟨e, b, hz⟩ := he
    simpa using hz.symm
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (signed_bound (fun _ => 0) (fun _ => false) (by simp))

/-- Only the surviving indices are reindexed, preserving repeated terms. -/
theorem weight_subsum (e : Fin n → ℕ) (b : Fin n → Bool) (I : Finset (Fin n)) :
    signedPowerWeight p (∑ i ∈ I, summand p (e i) (b i)) ≤ I.card := by
  let f := I.equivFin.symm
  refine signed_bound (fun j => e (f j)) (fun j => b (f j)) ?_
  exact (Equiv.sum_comp f (fun i : I => summand p (e i) (b i))).trans
    (Finset.sum_coe_sort I (fun i => summand p (e i) (b i)))

theorem shortest_nondegenerate (e : Fin n → ℕ) (b : Fin n → Bool)
    (hs : ∑ i, summand p (e i) (b i) = z) (hn : signedPowerWeight p z = n)
    (I : Finset (Fin n)) (hi : I.Nonempty) : ∑ i ∈ I, summand p (e i) (b i) ≠ 0 := by
  intro h
  have hc := Finset.sum_add_sum_compl I (fun i => summand p (e i) (b i))
  rw [hs, h, zero_add] at hc
  have hle := weight_subsum (p := p) e b Iᶜ
  rw [hc, hn, Finset.card_compl, Fintype.card_fin] at hle
  have := Finset.card_pos.mpr hi
  have hb : I.card ≤ n := (Finset.card_le_univ I).trans (Fintype.card_fin _).le
  omega

end SignedPowerCriterionEquidistributionPositiveEntropy
