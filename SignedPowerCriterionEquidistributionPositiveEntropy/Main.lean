/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Decay
public import SignedPowerCriterionEquidistributionPositiveEntropy.Estimate
public import SignedPowerCriterionEquidistributionPositiveEntropy.WindowCount
public import SignedPowerCriterionEquidistributionPositiveEntropy.PolynomialBound
public import SignedPowerCriterionEquidistributionPositiveEntropy.Arithmetic
public import SignedPowerCriterionEquidistributionPositiveEntropy.Converse
public import SignedPowerCriterionEquidistributionPositiveEntropy.Lower
public import SignedPowerCriterionEquidistributionPositiveEntropy.Diagonal
public import SignedPowerCriterionEquidistributionPositiveEntropy.Periodic
public import SignedPowerCriterionEquidistributionPositiveEntropy.Selection
public import SignedPowerCriterionEquidistributionPositiveEntropy.Full
public import SignedPowerCriterionEquidistributionPositiveEntropy.UniformInput
public import SignedPowerCriterionEquidistributionPositiveEntropy.Information
public import SignedPowerCriterionEquidistributionPositiveEntropy.Divergence
public import SignedPowerCriterionEquidistributionPositiveEntropy.Sliding
public import SignedPowerCriterionEquidistributionPositiveEntropy.Replacement
public import SignedPowerCriterionEquidistributionPositiveEntropy.Tuples
public import SignedPowerCriterionEquidistributionPositiveEntropy.Modular
public import SignedPowerCriterionEquidistributionPositiveEntropy.Character
public import SignedPowerCriterionEquidistributionPositiveEntropy.Weyl
public import SignedPowerCriterionEquidistributionPositiveEntropy.TailPhase
public import SignedPowerCriterionEquidistributionPositiveEntropy.PeriodicLower
public import SignedPowerCriterionEquidistributionPositiveEntropy.Spread
public import SignedPowerCriterionEquidistributionPositiveEntropy.Observed
public import SignedPowerCriterionEquidistributionPositiveEntropy.WindowInfo
public import SignedPowerCriterionEquidistributionPositiveEntropy.Resampling
public import SignedPowerCriterionEquidistributionPositiveEntropy.RowFrequency
public import SignedPowerCriterionEquidistributionPositiveEntropy.ProductRole
public import SignedPowerCriterionEquidistributionPositiveEntropy.GoodRows

/-!
# Applications of the dimension estimates

The zero-word and ternary formulas in the full dimension range follow
from the strong law. The arithmetic selection and unit equation reductions
are imported for use with the remaining ranges.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p d : ℕ} [Fact p.Prime] {M : Set ℕ} {W : Set (Fin d → Fin p)} {δ : ℝ}

theorem dimension_high (hM : M.Infinite) (hu : ∀ m ∈ M, Nat.Coprime m p)
    (hd : 1 ≤ d) (hW' : W ≠ Set.univ) (hδ : uniformCost p W ≤ δ) :
    ∀ E ∈ ({visitsInf p M W δ, visitsAll p M W δ} : Set (Set (PadicInt p))),
      dimH E = ENNReal.ofReal (min 1 (δ / uniformCost p W)) ∧
      packingDim E = ENNReal.ofReal (min 1 (δ / uniformCost p W)) := by
  rw [min_eq_left ((one_le_div (uniformCost_pos hW')).mpr hδ), ENNReal.ofReal_one]
  exact full_visits hM hu hd hδ

theorem ternary_cost : uniformCost 3 {w : Fin 1 → Fin 3 | w 0 ≠ 2} = 1 / 3 := by
  have h : {w : Fin 1 → Fin 3 | w 0 ≠ 2} =
      {fun _ => 0, fun _ => 1} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff,
      Fin.forall_fin_one]
    omega
  have hne : (fun _ : Fin 1 => (0 : Fin 3)) ≠ fun _ => 1 := by
    intro he
    exact zero_ne_one (congrFun he 0)
  rw [uniformCost, h, Set.ncard_pair hne]
  norm_num

theorem ternary_high (hδ : 1 / 3 ≤ δ) :
    let P := Set.range (fun n : ℕ => (2 : ℕ) ^ n)
    let W : Set (Fin 1 → Fin 3) := {w | w 0 ≠ 2}
    ∀ E ∈ ({visitsInf 3 P W δ, visitsAll 3 P W δ} : Set (Set (PadicInt 3))),
      dimH E = ENNReal.ofReal (min 1 (3 * δ)) ∧
      packingDim E = ENNReal.ofReal (min 1 (3 * δ)) := by
  intro P W
  have hP : P.Infinite := Set.infinite_range_of_injective
    (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective
  have hu : ∀ m ∈ P, Nat.Coprime m 3 := by
    rintro _ ⟨n,rfl⟩
    exact (by decide : Nat.Coprime 2 3).pow_left n
  rw [min_eq_left (show 1 ≤ 3 * δ by linarith), ENNReal.ofReal_one]
  exact full_visits hP hu (by decide : 1 ≤ 1) (ternary_cost.le.trans hδ)

/-- For targets containing zero, only the packing upper bound on the
infinite-visit set is needed to obtain the joint law. -/
theorem dimension_of_packing (hM : M.Infinite) (hu : ∀ m ∈ M, Nat.Coprime m p)
    (hd : 1 ≤ d) (hW : W ≠ Set.univ) (hw : (fun _ => 0) ∈ W)
    (hub : packingDim (visitsInf p M W δ) ≤ ENNReal.ofReal (min 1 (δ / uniformCost p W))) :
    ∀ E ∈ ({visitsInf p M W δ, visitsAll p M W δ} : Set (Set (PadicInt p))),
      dimH E = ENNReal.ofReal (min 1 (δ / uniformCost p W)) ∧
      packingDim E = ENNReal.ofReal (min 1 (δ / uniformCost p W)) := by
  intro E hE
  have hs : E ⊆ visitsInf p M W δ := by
    rcases hE with rfl | hE
    · exact Set.Subset.rfl
    · exact (Set.mem_singleton_iff.mp hE).subset.trans (visits_subset hM)
  have hb := (packing_mono hs).trans hub
  have hl := zero_word_lower hM hu hd hW hw δ E hE
  exact ⟨((dimH_le_packing E).trans hb).antisymm hl.1, hb.antisymm hl.2⟩

/-- The four lower bounds in the ternary specialization hold at every budget. -/
theorem ternary_lower (δ : ℝ) :
    let P := Set.range (fun n : ℕ => (2 : ℕ) ^ n)
    let W : Set (Fin 1 → Fin 3) := {w | w 0 ≠ 2}
    ∀ E ∈ ({visitsInf 3 P W δ, visitsAll 3 P W δ} : Set (Set (PadicInt 3))),
      ENNReal.ofReal (min 1 (3 * δ)) ≤ dimH E ∧
      ENNReal.ofReal (min 1 (3 * δ)) ≤ packingDim E := by
  intro P W
  have hP : P.Infinite := Set.infinite_range_of_injective
    (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective
  have hu : ∀ m ∈ P, Nat.Coprime m 3 := by
    rintro _ ⟨n,rfl⟩
    exact (by decide : Nat.Coprime 2 3).pow_left n
  have hW : W ≠ Set.univ := by
    intro he
    have hw : (fun _ => 2) ∈ W := he.symm ▸ Set.mem_univ _
    exact hw rfl
  have h := zero_word_lower hP hu (by decide : 1 ≤ 1) hW (by decide : (0 : Fin 3) ≠ 2) δ
  rw [show uniformCost 3 W = 1/3 from ternary_cost, show δ / (1/3) = 3*δ by ring] at h
  exact h

/-- The shifted dimension bound for arbitrary word targets. -/
theorem shifted_upper
    (hA : ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite)
    (hu : ∀ m ∈ M, Nat.Coprime m p) (hd : 1 ≤ d)
    (hw : W.Nonempty) (hw' : W ≠ Set.univ) (hδ : 0 ≤ δ)
    {J : ℕ → Set (PadicInt p)} (hJ : ∀ m ∈ M, packingDim (J m) = 0) :
    let E := shiftedVisitsInf p M W δ J
    let c := minCycleCost p W
    let F := max 0 (min 1 ((δ - c) / (uniformCost p W - c)))
    (δ < c → E = ∅) ∧ dimH E ≤ ENNReal.ofReal F ∧ packingDim E ≤ ENNReal.ofReal F ∧
      F ≤ min 1 (δ / uniformCost p W) := by
  rcases lt_or_ge δ (minCycleCost p W) with h|h
  · exact shifted_outer_ranges hd hw hw' hδ (.inl h) M J
  intro E c F
  have gap := cycle_lt_uniform hd hw hw'
  have bound : packingDim E ≤ ENNReal.ofReal F := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    exact le_min (packing_le_one E) (packing_from_uniform_input hA hu hd hw hw' hJ h
      (finite_estimate M hd hw hw'))
  exact ⟨fun hlt => shifted_empty hd hlt M J, (dimH_le_packing E).trans bound, bound,
    budget_le_uniform hδ (cycle_nonneg W) gap⟩

/-- Signed-power escape gives both dimension formulas for both visit sets
when the target contains the zero word. -/
theorem escape_implies_dimension (hM : M.Infinite) (hu : ∀ m ∈ M, Nat.Coprime m p)
    (hA : ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite) :
    ∀ (d : ℕ) (W : Set (Fin d → Fin p)) (δ : ℝ),
      1 ≤ d → W.Nonempty → W ≠ Set.univ → (fun _ => 0) ∈ W → δ ∈ Set.Icc 0 1 →
      ∀ E ∈ ({visitsInf p M W δ, visitsAll p M W δ} : Set (Set (PadicInt p))),
        dimH E = ENNReal.ofReal (min 1 (δ / uniformCost p W)) ∧
        packingDim E = ENNReal.ofReal (min 1 (δ / uniformCost p W)) := by
  intro d W δ hd hw hw' h0 hδ
  apply dimension_of_packing hM hu hd hw' h0
  rw [← singleton_shift]
  have h := shifted_upper (J := fun _ => {0}) hA hu hd hw hw' hδ.1
    (fun _ _ => packing_singleton _)
  exact h.2.2.1.trans (ENNReal.ofReal_le_ofReal h.2.2.2)

/-- Finite support supplies the periodic construction for arbitrary targets.
Here the upper bound uses signed-power escape explicitly. -/
theorem support_dimension_of_escape (hM : M.Infinite) (hu : ∀ m ∈ M, Nat.Coprime m p)
    (hA : ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite)
    (S : Finset ℕ) (hs : ∀ m ∈ M, ∀ q : ℕ, q.Prime → q ∣ m → q ∈ S)
    (hd : 1 ≤ d) (hw : W.Nonempty) (hw' : W ≠ Set.univ) (hδ : 0 ≤ δ) :
    let c := minCycleCost p W
    let F := max 0 (min 1 ((δ - c) / (uniformCost p W - c)))
    dimH (visitsInf p M W δ) = ENNReal.ofReal F ∧
      packingDim (visitsInf p M W δ) = ENNReal.ofReal F := by
  have h := shifted_upper (J := fun _ => {0}) hA hu hd hw hw' hδ
    (fun _ _ => packing_singleton _)
  rw [singleton_shift] at h
  have l := finite_support_lower hM hu S hs hd hw hw' δ
  exact ⟨h.2.1.antisymm l.1, h.2.2.1.antisymm l.2⟩

/-- Both dimension characterizations, including the single diagonal test. -/
theorem dimension_criteria (hM : M.Infinite) (hu : ∀ m ∈ M, Nat.Coprime m p) :
    let A := ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite
    let C := ∀ (d : ℕ) (W : Set (Fin d → Fin p)) (δ : ℝ),
      1 ≤ d → W.Nonempty → W ≠ Set.univ → (fun _ => 0) ∈ W → δ ∈ Set.Icc 0 1 →
      ∀ E ∈ ({visitsInf p M W δ, visitsAll p M W δ} : Set (Set (PadicInt p))),
        dimH E = ENNReal.ofReal (min 1 (δ / uniformCost p W)) ∧
        packingDim E = ENNReal.ofReal (min 1 (δ / uniformCost p W))
    (A ↔ C) ∧ (A ↔ ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      dimH (visitsInf p M (diagonalPairs p) δ) ≤
        ENNReal.ofReal (min 1 (δ / uniformCost p (diagonalPairs p)))) :=
  ⟨⟨escape_implies_dimension hM hu, dimension_implies_escape⟩,
    ⟨fun h => diagonal_of_dimension (escape_implies_dimension hM hu h),
      diagonal_implies_escape⟩⟩

/-- Specialize the zero-word law to the ternary alphabet and powers starting at two to the zero. -/
theorem ternary_of_escape
    (hA : ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ Set.range (fun n : ℕ => (2 : ℕ)^n) |
        signedPowerWeight 3 (↑(D * m) : ℤ) ≤ R}.Finite) :
    ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      let P := Set.range (fun n : ℕ => (2 : ℕ) ^ n)
      let W : Set (Fin 1 → Fin 3) := {w | w 0 ≠ 2}
      ∀ E ∈ ({visitsInf 3 P W δ, visitsAll 3 P W δ} : Set (Set (PadicInt 3))),
        dimH E = ENNReal.ofReal (min 1 (3 * δ)) ∧
        packingDim E = ENNReal.ofReal (min 1 (3 * δ)) := by
  intro δ hδ P W
  have hP : P.Infinite := Set.infinite_range_of_injective
    (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective
  have hu : ∀ m ∈ P, Nat.Coprime m 3 := by
    rintro _ ⟨n,rfl⟩
    exact (by decide : Nat.Coprime 2 3).pow_left n
  have hW : W ≠ Set.univ := by
    intro he
    have hw : (fun _ => 2) ∈ W := he.symm ▸ Set.mem_univ _
    exact hw rfl
  have h0 : (fun _ => 0) ∈ W := by exact (by decide : (0 : Fin 3) ≠ 2)
  have h := escape_implies_dimension hP hu hA 1 W δ le_rfl ⟨_,h0⟩ hW h0 hδ
  rw [show uniformCost 3 W = 1/3 from ternary_cost, show δ / (1/3) = 3*δ by ring] at h
  exact h

end SignedPowerCriterionEquidistributionPositiveEntropy
