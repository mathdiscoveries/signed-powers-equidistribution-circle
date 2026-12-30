/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Expansion

/-!
# Selection of rows

Given condition (A), the expansion lemma applies on any infinite subfamily.
Choose each new row with gaps greater than all previous exponents.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p : ℕ} [Fact p.Prime] {M N : Set ℕ}

private theorem select_finset {u : Filter ℕ} [u.NeBot] (hf : u ≤ cofinite)
    {r : ℕ} (e : ℕ → Fin r → ℕ) (P : ℕ → Prop)
    (h : ∀ b : ℕ, ∀ᶠ m in u, P m ∧ ∀ i j, i < j → e m j + b ≤ e m i)
    (q k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧
      (∀ m ∈ S, P m ∧ ∀ i j, i < j → e m j + q ≤ e m i) ∧
      ∀ m ∈ S, ∀ n ∈ S, m ≠ n → ∀ i j a b, i < j → a < b →
        e m i - e m j ≠ e n a - e n b := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨S,hS,hP,hd⟩ := ih
    let B := S.sup fun m => Finset.univ.sup (e m)
    obtain ⟨x,⟨hx,hgap⟩,hxS⟩ := ((h (B+1+q)).and
      (show ∀ᶠ x in u, x ∉ S from hf S.finite_toSet.compl_mem_cofinite)).exists
    have hbig (m) (hm : m ∈ S) (i j a b : Fin r) (hij : i < j) :
        e m a - e m b < e x i - e x j := by
      have hmB : e m a ≤ B := Finset.le_sup_of_le hm (Finset.le_sup (Finset.mem_univ a))
      have := hgap i j hij
      omega
    refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hxS, hS], ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_insert.mp hm with rfl|hm
      · exact ⟨hx, fun i j hij => by have := hgap i j hij; omega⟩
      exact hP m hm
    · intro m hm n hn hne i j a b hij hab
      rcases Finset.mem_insert.mp hm with rfl|hmS <;>
        rcases Finset.mem_insert.mp hn with rfl|hnS
      · exact (hne rfl).elim
      · exact (hbig _ hnS i j a b hij).ne'
      · exact (hbig _ hmS a b i j hab).ne
      · exact hd _ hmS _ hnS hne i j a b hij hab

/-- The number of terms is r+1. Index zero is the leading term and the
remaining r unit coefficients are shared by the selected multipliers. -/
theorem selection
    (hA : ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite)
    (hu : ∀ m ∈ M, Nat.Coprime m p) (hNM : N ⊆ M) (hN : N.Infinite)
    (r q k : ℕ) :
    ∃ (S : Finset ℕ) (a : Fin r → PadicInt p) (v : ℕ → PadicInt p)
        (e : ℕ → Fin (r+1) → ℕ), S.card = k ∧ (∀ i, IsUnit (a i)) ∧
      (∀ m ∈ S, (m ∈ N ∧ IsUnit (v m) ∧
        (∑ i, (Fin.cons (v m) a : Fin (r+1) → PadicInt p) i * (p : PadicInt p) ^ e m i) = m ∧
        e m (Fin.last r) = 0) ∧ ∀ i j, i < j → e m j + q ≤ e m i) ∧
      ∀ m ∈ S, ∀ n ∈ S, m ≠ n → ∀ i j a b, i < j → a < b →
        e m i - e m j ≠ e n a - e n b := by
  have := hN.cofinite_inf_principal_neBot
  let u := Ultrafilter.of (cofinite ⊓ principal N)
  have hf : (u : Filter ℕ) ≤ cofinite := (Ultrafilter.of_le _).trans inf_le_left
  have hn : ∀ᶠ m in (u : Filter ℕ), m ∈ N :=
    ((Ultrafilter.of_le _).trans inf_le_right : (u : Filter ℕ) ≤ principal N) (mem_principal_self N)
  obtain ⟨a,v,e,ha,h⟩ := common_expansion hA hu hf (hn.mono fun _ hm => hNM hm) r
  let P m := m ∈ N ∧ IsUnit (v m) ∧
    (∑ i, (Fin.cons (v m) a : Fin (r+1) → PadicInt p) i * (p : PadicInt p) ^ e m i) = m ∧
      e m (Fin.last r) = 0
  obtain ⟨S,hS,hs,hd⟩ := select_finset hf e P (fun b => (hn.and (h b)).mono fun m h =>
    ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩) q k
  exact ⟨S,a,v,e,hS,ha,hs,hd⟩

end SignedPowerCriterionEquidistributionPositiveEntropy
