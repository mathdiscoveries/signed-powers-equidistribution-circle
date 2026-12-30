/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Role
public import SignedPowerCriterionEquidistributionPositiveEntropy.Selection

/-!
# Future positions in separated rows

At fixed role l and base position j a row i determines its output
position v as j plus its exponent at l. A collision among two future
sets forces equality of positive differences of exponents.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {K r N q : ℕ}

/-- The index set at j consists of rows for which the determined output
position is in the allowed range. Each active row has exactly one future
position per later role. -/
theorem future_positions (e : Fin K → Fin r → ℕ) (l : Fin r) (hq : 0 < q)
    (hg : ∀ i a b, a < b → e i b + q ≤ e i a)
    (hd : ∀ i i', i ≠ i' → ∀ a b c d, a < b → c < d →
      e i a - e i b ≠ e i' c - e i' d)
    (T : Fin N → Finset (Fin K))
    (ht : ∀ j, ∀ i ∈ T j, j.val + e i l + q ≤ N) :
    ∃ F : Fin N → Fin K → Finset (Fin N),
      (∀ j, ∀ i ∈ T j, ∀ u, u ∈ F j i ↔
        ∃ b : Fin r, l < b ∧ u.val = j.val + e i l - e i b) ∧
      (∀ j, ∀ i ∈ T j, (F j i).card = (Ioi l).card) ∧
      (∀ j, ∀ i ∈ T j, ∀ i' ∈ T j, i ≠ i' → Disjoint (F j i) (F j i')) := by
  let f := fun (j : Fin N) (i : Fin K) (b : Fin r) =>
    if h : j.val + e i l - e i b < N then (⟨_,h⟩ : Fin N) else j
  have hv : ∀ j, ∀ i ∈ T j, ∀ b, (f j i b).val = j.val + e i l - e i b := by
    intro j i hi b
    have h := ht j i hi
    simp [f,show j.val + e i l - e i b < N by omega]
  let F := fun j i => (Ioi l).image (f j i)
  have hm : ∀ j, ∀ i ∈ T j, ∀ u, u ∈ F j i ↔
      ∃ b : Fin r, l < b ∧ u.val = j.val + e i l - e i b := by
    intro j i hi u
    simp only [F,mem_image, mem_Ioi, Fin.ext_iff, hv j i hi]
    exact exists_congr fun b => and_congr_right fun _ => eq_comm
  refine ⟨F,hm,?_,?_⟩
  · intro j i hi
    apply card_image_of_injOn
    intro a ha b hb he
    have ha' := hg i l a (mem_Ioi.mp ha)
    have hb' := hg i l b (mem_Ioi.mp hb)
    have hval := congrArg Fin.val he
    rw [hv j i hi,hv j i hi] at hval
    rcases lt_trichotomy a b with h|h|h
    · have := hg i a b h
      omega
    · exact h
    · have := hg i b a h
      omega
  · intro j i hi i' hi' hne
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨a,ha,he⟩ := (hm j i hi u).mp hu
    obtain ⟨b,hb,he'⟩ := (hm j i' hi' u).mp hu'
    exact hd i i' hne l a l b ha hb (by omega)

/-- Apply the one-role estimate using only the separation data and
the information and error bounds, without assuming disjointness anew. -/
theorem separated_role_error {ρ L p : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hK : 0 < K) (e : Fin K → Fin r → ℕ) (l : Fin r) (hq : 0 < q)
    (hg : ∀ i a b, a < b → e i b + q ≤ e i a)
    (hd : ∀ i i', i ≠ i' → ∀ a b c d, a < b → c < d →
      e i a - e i b ≠ e i' c - e i' d)
    (T : Fin N → Finset (Fin K))
    (ht : ∀ j, ∀ i ∈ T j, j.val + e i l + q ≤ N)
    (I : Fin N → Finset (Fin N) → ℝ) (hm : ∀ j, Monotone (I j))
    (hi : ∀ j S, I j S ∈ Set.Icc 0 (q : ℝ))
    (hs : ∀ S : Finset (Fin N), ∑ j, I j S ≤ (q : ℝ) * S.card * L)
    (err : Fin N → Fin K → ℝ)
    (herr : ∀ j, ∀ i ∈ T j, ∀ S : Finset (Fin N),
      (∀ u, u ∈ S ↔ ∃ b : Fin r, l < b ∧ u.val = j.val + e i l - e i b) →
        err j i ≤ 2 * Real.sqrt (Real.log p * I j S)) :
    (∑ j, ∑ i ∈ T j, err j i) ≤
      2 * Real.sqrt (Real.log p) * (N * (K : ℝ)) *
        Real.sqrt (q * ρ * L + q / Real.sqrt (K * ρ ^ (Ioi l).card)) := by
  obtain ⟨F,hF,hc,hdis⟩ := future_positions e l hq hg hd T ht
  have hT : ∀ j, (T j).card ≤ K := fun j => by
    simpa using card_le_univ (T j)
  simpa using role_error hρ hρ' (Nat.cast_nonneg q) hK I hm hi hs T hT F hc hdis err
    (fun j i hi => herr j i hi _ (hF j i hi))

end SignedPowerCriterionEquidistributionPositiveEntropy
