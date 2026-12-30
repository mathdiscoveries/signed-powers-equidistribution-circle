/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Signed
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Descent of a common p-adic coefficient list

Instead of selecting a basis of the row space, apply a rational linear
functional on the p-adic field taking one to one. The same functional
works for arbitrarily many rows. Clearing the finitely many denominators
gives the fixed multiplier in condition (A).
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p : ℕ}

theorem weight_add (p : ℕ) (x y : ℤ) :
    signedPowerWeight p (x + y) ≤ signedPowerWeight p x + signedPowerWeight p y := by
  obtain ⟨e,b,h⟩ := signed_exists p x
  obtain ⟨f,c,k⟩ := signed_exists p y
  apply signed_bound (Fin.append e f) (Fin.append b c)
  rw [Fin.sum_univ_add]
  simpa using congrArg₂ (· + ·) h k

theorem weight_mul_pow (p : ℕ) (z : ℤ) (n : ℕ) :
    signedPowerWeight p (z * p ^ n) ≤ signedPowerWeight p z := by
  obtain ⟨e,b,h⟩ := signed_exists p z
  apply signed_bound (fun i => e i + n) b
  conv => rhs; rw [← h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [summand, pow_add, ite_mul]

theorem weight_sum {ι : Type} (S : Finset ι) (p : ℕ) (b : ι → ℤ) (e : ι → ℕ) :
    signedPowerWeight p (∑ i ∈ S, b i * p ^ e i) ≤ ∑ i ∈ S, signedPowerWeight p (b i) := by
  induction S using Finset.induction_on with
  | empty => simp [weight_zero_iff]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (weight_add _ _ _).trans (Nat.add_le_add (weight_mul_pow _ _ _) ih)

private theorem common_denominator {ι : Type} [Fintype ι] (a : ι → ℚ) :
    ∃ (D : ℕ) (b : ι → ℤ), 0 < D ∧ ∀ i, (b i : ℚ) = (D : ℚ) * a i := by
  let D := ∏ i, (a i).den
  have hd (i) : (a i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (a j).den) (Finset.mem_univ i)
  choose k hk using hd
  refine ⟨D, fun i => (k i : ℤ) * (a i).num, Finset.prod_pos (fun i _ => (a i).den_pos), ?_⟩
  intro i
  rw [hk i, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm _ (k i : ℚ), mul_assoc,
    Rat.den_mul_eq_num]

variable [hp : Fact p.Prime]

theorem common_scale {ι : Type} [Fintype ι] (v : ι → PadicInt p) :
    ∃ D R : ℕ, 0 < D ∧ 1 ≤ R ∧ ∀ (m : ℕ) (e : ι → ℕ),
      (∑ i, v i * (p : PadicInt p) ^ e i) = (m : PadicInt p) →
        signedPowerWeight p (↑(D*m) : ℤ) ≤ R := by
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℚ_[p]) ≠ 0)
  obtain ⟨D,b,hD,hb⟩ := common_denominator (fun i => L (v i : ℚ_[p]))
  refine ⟨D, (∑ i, signedPowerWeight p (b i)) + 1, hD, Nat.le_add_left _ _, ?_⟩
  intro m e he
  have hc := congrArg (fun x : PadicInt p => (x : ℚ_[p])) he
  simp only [PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at hc
  have hr : (∑ i, L (v i : ℚ_[p]) * (p : ℚ) ^ e i) = m := by
    have hh := congrArg L hc
    rw [map_sum] at hh
    have hlin (x : ℚ_[p]) (n : ℕ) : L (x * n) = L x * n := by
      rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]
    simp only [← Nat.cast_pow, hlin] at hh ⊢
    rw [← one_mul (m : ℚ_[p]), hlin, hL, one_mul] at hh
    exact hh
  have heq : (↑(D*m) : ℤ) = ∑ i, b i * (p : ℤ) ^ e i := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp_rw [hb, mul_assoc]
    rw [← Finset.mul_sum, hr]
  rw [heq]
  exact (weight_sum _ _ _ _).trans (Nat.le_succ _)

theorem common_rows_finite {M : Set ℕ} (hA : ∀ D R : ℕ, 0 < D → 1 ≤ R →
    {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite)
    {ι : Type} [Fintype ι] (v : ι → PadicInt p) :
    {m ∈ M | ∃ e : ι → ℕ, (∑ i, v i * (p : PadicInt p) ^ e i) = m}.Finite := by
  obtain ⟨D,R,hD,hR,h⟩ := common_scale v
  apply (hA D R hD hR).subset
  rintro m ⟨hm,e,he⟩
  exact ⟨hm,h m e he⟩

end SignedPowerCriterionEquidistributionPositiveEntropy
