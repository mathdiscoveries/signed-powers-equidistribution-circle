/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Signed
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Reduction to a rational unit equation

A failure of signed-power growth on a set with finite prime support
would give infinitely many nondegenerate solutions with fixed coefficients
in a finitely generated group. The reduced denominator of each coordinate
recovers the multiplier.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p D R m : ℕ}

/-- Positive natural numbers represented in the unit group, extended by one at zero. -/
private def unitNat (a : ℕ) : ℚˣ :=
  if h : (a : ℚ) ≠ 0 then Units.mk0 _ h else 1

private theorem coe_unitNat {a : ℕ} (ha : 0 < a) : (unitNat a : ℚ) = a := by
  simp [unitNat, ha.ne']

private theorem unit_mem {G : Subgroup ℚˣ} (hm : 0 < m)
    (hs : ∀ q : ℕ, q.Prime → q ∣ m → unitNat q ∈ G) : unitNat m ∈ G := by
  induction m using induction_on_primes with
  | zero => omega
  | one => simp [unitNat]
  | prime_mul q a hq ih =>
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have he : unitNat (q*a) = unitNat q * unitNat a := by
      ext
      rw [Units.val_mul, coe_unitNat hm, coe_unitNat hq.pos, coe_unitNat ha, Nat.cast_mul]
    rw [he]
    exact G.mul_mem (hs q hq (dvd_mul_right _ _))
      (ih ha fun r hr h => hs r hr (dvd_mul_of_dvd_right h _))

theorem coordinate_den (hm : 0 < m) (hu : Nat.Coprime m p) (e : ℕ) :
    ((p : ℚ) ^ e / m).den = m := by
  have h := Rat.den_div_eq_of_coprime (a := ↑(p ^ e)) (b := ↑m)
    (by positivity) (by simpa using hu.symm.pow_left e)
  simpa using h

private theorem scaled_sum {n : ℕ} (e : Fin n → ℕ) (b : Fin n → Bool)
    (I : Finset (Fin n)) :
    (∑ i ∈ I, (if b i then (-1 : ℚ) else 1) / D * ((p : ℚ)^e i / m)) =
      (↑(∑ i ∈ I, summand p (e i) (b i)) : ℚ) / (↑D * ↑m) := by
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_div_comm]
  cases h : b i <;> simp [summand]

/-- The arithmetic obstruction in exactly the fixed-coefficient form of a unit equation. -/
theorem unit_equation_obstruction [hp : Fact p.Prime] {M : Set ℕ}
    (hu : ∀ m ∈ M, 0 < m ∧ Nat.Coprime m p)
    (S : Finset ℕ) (hs : ∀ m ∈ M, ∀ q : ℕ, q.Prime → q ∣ m → q ∈ S)
    (hD : 0 < D)
    (hbad : {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Infinite) :
    ∃ (n : ℕ) (G : Finset ℚˣ) (a : Fin (n+1) → ℚ),
      {x : Fin (n+1) → ℚˣ | (∀ i, x i ∈ Subgroup.closure (G : Set ℚˣ)) ∧
        (∑ i, a i * (x i : ℚ)) = 1 ∧
        ∀ I : Finset (Fin (n+1)), I.Nonempty → (∑ i ∈ I, a i * (x i : ℚ)) ≠ 0}.Infinite := by
  let G := (insert p S).image unitNat
  let Γ := Subgroup.closure (G : Set ℚˣ)
  have hg (q : ℕ) (hq : q ∈ insert p S) : unitNat q ∈ Γ :=
    Subgroup.subset_closure (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  let T := fun (n : ℕ) (a : Fin (n+1) → ℚ) =>
    {x : Fin (n+1) → ℚˣ | (∀ i, x i ∈ Γ) ∧ (∑ i, a i * (x i : ℚ)) = 1 ∧
        ∀ I : Finset (Fin (n+1)), I.Nonempty → (∑ i ∈ I, a i * (x i : ℚ)) ≠ 0}
  let A := fun (n : ℕ) (b : Fin (n+1) → Bool) (i : Fin (n+1)) =>
    (if b i then (-1 : ℚ) else 1) / D
  by_contra h
  have hf (n : ℕ) (a : Fin (n+1) → ℚ) : (T n a).Finite :=
    Classical.byContradiction fun hi => h ⟨n, G, a, hi⟩
  have hall : (⋃ n ∈ Finset.range R, ⋃ b : Fin (n+1) → Bool,
      (fun x : Fin (n+1) → ℚˣ => (x 0 : ℚ).den) '' T n (A n b)).Finite :=
    (Finset.finite_toSet _).biUnion fun n _ =>
      Set.finite_iUnion fun b => (hf n (A n b)).image _
  apply hbad
  refine hall.subset ?_
  rintro m ⟨hm, hw⟩
  obtain ⟨hm0, hc⟩ := hu m hm
  have hmG : unitNat m ∈ Γ :=
    unit_mem hm0 fun q hq hd => hg q (Finset.mem_insert_of_mem (hs m hm q hq hd))
  have hw0 : signedPowerWeight p (↑(D*m) : ℤ) ≠ 0 :=
    mt weight_zero_iff.mp (by positivity)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hw0
  have hex := signed_exists p (↑(D*m) : ℤ)
  rw [hn] at hex
  obtain ⟨e,b,he⟩ := hex
  let x := fun i => unitNat p ^ e i / unitNat m
  have hx (i) : (x i : ℚ) = (p : ℚ)^e i / m := by
    simp [x, coe_unitNat hp.out.pos, coe_unitNat hm0]
  refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega), Set.mem_iUnion.mpr
    ⟨b, x, ⟨fun i => Γ.div_mem (Γ.pow_mem (hg p (Finset.mem_insert_self _ _)) _) hmG,
      ?_, ?_⟩, (congrArg Rat.den (hx 0)).trans (coordinate_den hm0 hc _)⟩⟩
  · simp only [A, hx]
    rw [scaled_sum, he, Int.cast_natCast, Nat.cast_mul, div_self (by positivity)]
  · intro I hi
    simp only [A, hx]
    rw [scaled_sum]
    exact div_ne_zero (Int.cast_ne_zero.mpr (shortest_nondegenerate e b he hn I hi))
      (by positivity)

end SignedPowerCriterionEquidistributionPositiveEntropy
