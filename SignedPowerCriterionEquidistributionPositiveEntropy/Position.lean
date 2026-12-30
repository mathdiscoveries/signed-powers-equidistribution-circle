/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Prefix

/-!
# Encoding a sequence of blocks

Compactness realizes the partial sums of prescribed blocks as the residues
of a p-adic integer. The construction also permits blocks encoding an
integer by the position of one nonzero digit.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p : ℕ} [hp : Fact p.Prime]

/-- The prefix formula is also used to count signed powers after multiplication. -/
theorem block_encoding (L : ℕ) (a : ℕ → ℕ) (ha : ∀ i, a i < p ^ L) :
    ∃ y : PadicInt p, ∀ n : ℕ, (PadicInt.toZModPow (L*n) y).val =
      ∑ i ∈ Finset.range n, p ^ (L*i) * a i := by
  let b (n : ℕ) := ∑ i ∈ Finset.range n, p ^ (L*i) * a i
  have hb (n : ℕ) : b n < p ^ (L*n) := by
    induction n with
    | zero => simp [b]
    | succ n ih =>
      rw [show b (n+1) = b n + p ^ (L*n) * a n from Finset.sum_range_succ _ _,
        Nat.mul_succ, pow_add]
      exact (Nat.add_lt_add_right ih _).trans_le (by
        rw [add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (ha n))
  let V (n : ℕ) := {y : PadicInt p | PadicInt.toZModPow (L*n) y = ↑(b n)}
  have hc (n : ℕ) : IsClosed (V n) := by
    unfold V
    rw [residue_closedBall]
    exact Metric.isClosed_closedBall
  have hn (n : ℕ) : (V n).Nonempty := ⟨b n, map_natCast _ _⟩
  have hs (n : ℕ) : V (n+1) ⊆ V n := by
    intro y hy
    change PadicInt.toZModPow _ y = _ at hy ⊢
    have hle := Nat.mul_le_mul_left L (Nat.le_succ n)
    rw [← PadicInt.cast_toZModPow _ _ hle, hy, ZMod.cast_natCast (pow_dvd_pow p hle),
      show b (n+1) = b n + p ^ (L*n) * a n from Finset.sum_range_succ _ _,
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    V hs hn (hc 0).isCompact hc
  refine ⟨y, fun n => ?_⟩
  have h : PadicInt.toZModPow (L*n) y = ↑(b n) := Set.mem_iInter.mp hy n
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (hb n)]

private theorem split_block (x : PadicInt p) (k i : ℕ) :
    let B := (PadicInt.toZModPow (k*(i+1)) x).val
    B / p^(k*i) < p^k ∧ B = (PadicInt.toZModPow (k*i) x).val + p^(k*i) * (B / p^(k*i)) := by
  dsimp only
  constructor
  · rw [Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos _), mul_comm (p^k), ← pow_add, ← Nat.mul_succ]
    exact ZMod.val_lt _
  · rw [← PadicInt.cast_toZModPow _ _ (Nat.mul_le_mul_left k (Nat.le_succ i)) x,
      ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_add_div]

/-- Each block has a single one. Its offset records a block of k input digits. -/
theorem sparse_code (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ (f : PadicInt p → PadicInt p) (e : PadicInt p → ℕ → ℕ),
      (∀ x n, (PadicInt.toZModPow (p^k*n) (f x)).val =
        ∑ i ∈ Finset.range n, p^(e x i)) ∧
      ∀ x y n, PadicInt.toZModPow (p^k*n) (f x) = PadicInt.toZModPow (p^k*n) (f y) →
        PadicInt.toZModPow (k*n) x = PadicInt.toZModPow (k*n) y := by
  have hp : p.Prime := Fact.out
  let u (x : PadicInt p) (i : ℕ) := (PadicInt.toZModPow (k*(i+1)) x).val / p^(k*i)
  choose f hf using fun x : PadicInt p => block_encoding (p := p) (p^k)
    (fun i => p^(u x i)) (fun i => pow_lt_pow_right₀ hp.one_lt (split_block x k i).1)
  refine ⟨f, fun x i => p^k*i + u x i, fun x n => ?_, fun x y n => ?_⟩
  · simp only [hf, pow_add]
  induction n with
  | zero =>
    rw [mul_zero, mul_zero]
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact fun _ => Subsingleton.elim _ _
  | succ i ih =>
    intro h
    have he : PadicInt.toZModPow (p^k*i) (f x) = PadicInt.toZModPow (p^k*i) (f y) := by
      have hle := Nat.mul_le_mul_left (p^k) (Nat.le_succ i)
      rw [← PadicInt.cast_toZModPow _ _ hle, ← PadicInt.cast_toZModPow _ _ hle (f y), h]
    have hprev := ih he
    have h1 := congrArg ZMod.val h
    have h2 := congrArg ZMod.val he
    rw [hf, hf, Finset.sum_range_succ, Finset.sum_range_succ] at h1
    rw [hf, hf] at h2
    rw [h2] at h1
    have hu : u x i = u y i := (pow_right_strictMono₀ hp.one_lt).injective
      (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (Nat.add_left_cancel h1))
    apply ZMod.val_injective
    rw [(split_block x k i).2, (split_block y k i).2, hprev]
    exact congrArg (fun z => (PadicInt.toZModPow (k*i) y).val + p^(k*i)*z) hu

end SignedPowerCriterionEquidistributionPositiveEntropy
