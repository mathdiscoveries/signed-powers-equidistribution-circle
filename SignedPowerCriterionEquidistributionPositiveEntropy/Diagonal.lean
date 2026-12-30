/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Decoder
public import SignedPowerCriterionEquidistributionPositiveEntropy.Sparse
public import SignedPowerCriterionEquidistributionPositiveEntropy.Bounds

/-!
# The diagonal test forces signed-power escape

For an infinite family of short expansions at one dilation, the sparse
code has more dimension than the proposed upper bound at a suitable
budget. The test therefore implies (A), as does the full law (C).
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Metric

variable {p : ℕ} [hp : Fact p.Prime] {M : Set ℕ}

private theorem sparse_budget (p R : ℕ) [h : Fact p.Prime] {U : ℝ}
    (hU : 0 < U) (h1 : U < 1) :
    ∃ k : ℕ, 0 < k ∧
      let δ := 2 * R * ((p : ℝ) * (1 - (p : ℝ)⁻¹)⁻¹) / (p^k : ℕ)
      δ ∈ Set.Icc (0 : ℝ) 1 ∧ δ / U < (k : ℝ) / (p^k : ℕ) := by
  let C := 2 * R * ((p : ℝ) * (1 - (p : ℝ)⁻¹)⁻¹)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast h.out.one_lt
  have hi : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (C / U)
  have hk' : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg hc hU.le) hk
  have hp0 : 0 < p := h.out.pos
  have hh : C / (p^k : ℕ) / U < (k : ℝ) / (p^k : ℕ) := by
    rw [div_right_comm]
    exact div_lt_div_of_pos_right hk (by positivity)
  have hle : k ≤ p^k := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left h.out.two_le _)
  have hle' : (k : ℝ) / (p^k : ℕ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hle)
  exact ⟨k, by exact_mod_cast hk', ⟨div_nonneg hc (by positivity),
    ((div_lt_one hU).mp (hh.trans_le hle')).le.trans h1.le⟩, hh⟩

/-- The single Hausdorff upper test implies (A) for every positive dilation. -/
theorem diagonal_implies_escape
    (h : ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      dimH (visitsInf p M (diagonalPairs p) δ) ≤
        ENNReal.ofReal (min 1 (δ / uniformCost p (diagonalPairs p)))) :
    ∀ D R : ℕ, 0 < D → 1 ≤ R → {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite := by
  intro D R hD _
  by_contra hbad
  have hw : diagonalPairs p ≠ Set.univ := by
    let w : Fin 2 → Fin p := fun i => ⟨i.val, i.isLt.trans_le hp.out.two_le⟩
    intro he
    have he' : w ∈ diagonalPairs p := he.symm ▸ Set.mem_univ _
    have hn : (0 : ℕ) = 1 := congrArg Fin.val (show w 0 = w 1 from he')
    omega
  have hw' : (diagonalPairs p).Nonempty := ⟨fun _ => 0, rfl⟩
  obtain ⟨k, hk, hδ, hlt⟩ := sparse_budget p R (uniformCost_pos hw) (uniformCost_lt_one hw')
  let δ := 2 * R * ((p : ℝ) * (1 - (p : ℝ)⁻¹)⁻¹) / (p^k : ℕ)
  obtain ⟨f, a, hf, hdec⟩ := sparse_code p k
  have hL := pow_pos hp.out.pos k
  have hs : (fun x : PadicInt p => (D : PadicInt p) * x) '' Set.range f ⊆
      visitsInf p M (diagonalPairs p) δ := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine Set.Infinite.mono ?_ hbad
    rintro m ⟨hm, hm'⟩
    refine ⟨hm, ?_⟩
    rw [← mul_assoc, mul_comm (m : PadicInt p), ← Nat.cast_mul]
    exact sparse_upperCost hL (hf x) hm'
  have hb := (decoder_dimension hk hL f hdec).trans
    ((scale_dimension hD _).trans ((dimH_mono hs).trans (h δ hδ)))
  have hpos : 0 < (k : ℝ) / (p^k : ℕ) := by positivity
  exact (not_lt_of_ge hb) ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr
    ((min_le_right _ _).trans_lt hlt))

theorem dimension_implies_escape
    (h : ∀ (d : ℕ) (W : Set (Fin d → Fin p)) (δ : ℝ),
      1 ≤ d → W.Nonempty → W ≠ Set.univ → (fun _ => 0) ∈ W → δ ∈ Set.Icc 0 1 →
      ∀ E ∈ ({visitsInf p M W δ, visitsAll p M W δ} : Set (Set (PadicInt p))),
        dimH E = ENNReal.ofReal (min 1 (δ / uniformCost p W)) ∧
        packingDim E = ENNReal.ofReal (min 1 (δ / uniformCost p W))) :
    ∀ D R : ℕ, 0 < D → 1 ≤ R → {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite :=
  diagonal_implies_escape (diagonal_of_dimension h)

end SignedPowerCriterionEquidistributionPositiveEntropy
