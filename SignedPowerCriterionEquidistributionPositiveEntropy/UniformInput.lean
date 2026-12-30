/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Cover
public import SignedPowerCriterionEquidistributionPositiveEntropy.Bounds

/-!
# Using the cost inequality on uniform input laws

A nonempty set of successful residues gives a uniform law by choosing
one successful lift of each residue. The entropy is the logarithm of
the number of residues. Only this instance of the finite entropy
estimate is needed in the covering argument.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p d k : ℕ} [hp : Fact p.Prime] {W : Set (Fin d → Fin p)} {δ η ε : ℝ}
  {M : Set ℕ}

/-- The uniform-input specialization of the finite cost estimate yields
the exponential bound on the count in Section 6. -/
theorem count_from_uniform_input (hk : 0 < k) (m : Fin k → ℕ)
    (hgap : minCycleCost p W < uniformCost p W)
    {n : ℕ} (hn : 0 < n) (b : Fin k → PadicInt p)
    (h : ∀ (l : ℕ) (_ : 0 < l) (x : Fin l → PadicInt p),
      Function.Injective (fun j => PadicInt.toZModPow n (x j)) →
      (minCycleCost p W + (uniformCost p W - minCycleCost p W) *
        (Real.logb p l / n) - ε) * l * k ≤
      ∑ i, ∑ j, prefixCost W n ((m i : PadicInt p) * x j + b i)) :
    ((PadicInt.toZModPow n '' {x | ∀ i,
        prefixCost W n ((m i : PadicInt p) * x + b i) ≤ η}).ncard : ℝ) ≤
    (p : ℝ) ^ ((η - minCycleCost p W + ε) /
      (uniformCost p W - minCycleCost p W) * n) := by
  let S := {x | ∀ i, prefixCost W n ((m i : PadicInt p) * x + b i) ≤ η}
  let T := PadicInt.toZModPow n '' S
  let l := T.ncard
  change (l : ℝ) ≤ _
  rcases Nat.eq_zero_or_pos l with h0|hl
  · rw [h0,Nat.cast_zero]
    positivity
  have ht : Fintype.card T = l := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let f := (Fintype.equivFinOfCardEq ht).symm
  have rep : ∀ j : Fin l, ∃ x ∈ S, PadicInt.toZModPow n x = (f j).val :=
    fun j => (f j).property
  choose x hx hx' using rep
  have hi : Function.Injective (fun j => PadicInt.toZModPow n (x j)) := by
    intro i j he
    apply f.injective
    exact Subtype.ext ((hx' i).symm.trans (he.trans (hx' j)))
  have ha := h l hl x hi
  have hu : (∑ i, ∑ j, prefixCost W n ((m i : PadicInt p) * x j + b i)) ≤ η * l * k := by
    calc
      _ ≤ ∑ _ : Fin k, ∑ _ : Fin l, η :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hx j i
      _ = _ := by simp [mul_comm, mul_left_comm]
  have hb := (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hl : 0 < (l : ℝ))).mp
    ((mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hk : 0 < (k : ℝ))).mp (ha.trans hu))
  rw [← Real.logb_le_iff_le_rpow (by exact_mod_cast hp.out.one_lt : 1 < (p : ℝ))
    (Nat.cast_pos.mpr hl), ← div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ)),
    le_div_iff₀ (sub_pos.mpr hgap)]
  linarith

/-- Reduction of the intermediate packing upper bound to a separated-row
estimate on finite uniform laws, with arbitrarily small positive error. -/
theorem packing_from_uniform_input
    (hA : ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite)
    (hu : ∀ m ∈ M, Nat.Coprime m p) (hd : 1 ≤ d)
    (hW : W.Nonempty) (hW' : W ≠ Set.univ)
    {J : ℕ → Set (PadicInt p)} (hJ : ∀ m ∈ M, packingDim (J m) = 0)
    (hδ : minCycleCost p W ≤ δ)
    (hfin : ∀ ε : ℝ, 0 < ε → ∃ r q k : ℕ, 0 < k ∧
      ∀ (m : Fin k → ℕ) (a : Fin r → PadicInt p) (v : Fin k → PadicInt p)
      (e : Fin k → Fin (r+1) → ℕ), Function.Injective m → (∀ i, IsUnit (a i)) →
      (∀ i, m i ∈ M ∧ IsUnit (v i) ∧
        (∑ j, (Fin.cons (v i) a : Fin (r+1) → PadicInt p) j * (p : PadicInt p) ^ e i j)
          = m i ∧ e i (Fin.last r) = 0) →
      (∀ i j l, j < l → e i l + q ≤ e i j) →
      (∀ i i', i ≠ i' → ∀ j l u w, j < l → u < w → e i j - e i l ≠ e i' u - e i' w) →
      ∀ᶠ n : ℕ in atTop, ∀ (b : Fin k → PadicInt p)
        (l : ℕ) (_ : 0 < l) (x : Fin l → PadicInt p),
        Function.Injective (fun j => PadicInt.toZModPow n (x j)) →
        (minCycleCost p W + (uniformCost p W - minCycleCost p W) *
          (Real.logb p l / n) - ε) * l * k ≤
        ∑ i, ∑ j, prefixCost W n ((m i : PadicInt p) * x j + b i)) :
    packingDim (shiftedVisitsInf p M W δ J) ≤
      ENNReal.ofReal ((δ - minCycleCost p W) / (uniformCost p W - minCycleCost p W)) := by
  let c := minCycleCost p W
  let U := uniformCost p W
  have hg : c < U := cycle_lt_uniform hd hW hW'
  let g := fun ε : ℝ => (δ + ε - c + ε) / (U - c)
  have ht : Tendsto (fun ε => ENNReal.ofReal (g ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal ((δ - c) / (U - c)))) := by
    have hc : Continuous (fun ε => ENNReal.ofReal (g ε)) :=
      ENNReal.continuous_ofReal.comp (show Continuous g by unfold g; fun_prop)
    simpa [g] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨r,q,K,hK,h⟩ := hfin ε hε
  have hs : 0 ≤ g ε :=
    div_nonneg (by unfold c; linarith) (sub_nonneg.mpr hg.le)
  refine shifted_of_counts hA hu hd hJ (lt_add_of_pos_right δ hε) hs r q K ?_
  intro m a v e hi ha hm he hdif
  filter_upwards [h m a v e hi ha hm he hdif, eventually_gt_atTop 0] with n hn hn0
  exact fun b => count_from_uniform_input hK m hg hn0 b (hn b)

end SignedPowerCriterionEquidistributionPositiveEntropy
