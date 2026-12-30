/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Main
public import SignedPowerCriterionEquidistributionPositiveEntropy.UnitEquation

/-!
# Assembly of the signed-power criterion

This module isolates the use of finiteness of nondegenerate solutions in a
finitely generated rational multiplicative group.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology

/-- For an infinite family of positive multipliers prime to p, signed-power
growth is equivalent to full weak convergence for all ergodic positive-entropy
laws invariant under multiplication by p, to the four dimension identities for
targets containing the zero word, and to the diagonal Hausdorff test.
The shifted bounds under signed-power growth allow arbitrary admissible
word targets and packing-null shift sets. -/
theorem signedPowerEquivalences (p : ℕ) [Fact p.Prime] (M : Set ℕ)
    (hM : M.Infinite) (hu : ∀ m ∈ M, 0 < m ∧ Nat.Coprime m p) :
    let A := ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite
    let B := ∀ μ : ProbabilityMeasure (AddCircle (1 : ℝ)),
      Ergodic (timesMap p) μ.toMeasure → 0 < entropyBase p (timesMap p) μ →
      Tendsto (fun m => timesPushforward m μ)
        (atTop ⊓ principal M) (𝓝 circleLebesgue)
    let C := ∀ (d : ℕ) (W : Set (Fin d → Fin p)) (δ : ℝ),
      1 ≤ d → W.Nonempty → W ≠ Set.univ → (fun _ => 0) ∈ W → δ ∈ Set.Icc 0 1 →
      ∀ E ∈ ({visitsInf p M W δ, visitsAll p M W δ} : Set (Set (PadicInt p))),
        dimH E = ENNReal.ofReal (min 1 (δ / uniformCost p W)) ∧
        packingDim E = ENNReal.ofReal (min 1 (δ / uniformCost p W))
    (A ↔ B) ∧ (A ↔ C) ∧
    (A ↔ ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      dimH (visitsInf p M (diagonalPairs p) δ) ≤
        ENNReal.ofReal (min 1 (δ / uniformCost p (diagonalPairs p)))) ∧
    (A → ∀ (d : ℕ) (W : Set (Fin d → Fin p)) (δ : ℝ) (J : ℕ → Set (PadicInt p)),
      1 ≤ d → W.Nonempty → W ≠ Set.univ → δ ∈ Set.Icc 0 1 →
      (∀ m ∈ M, packingDim (J m) = 0) →
      let E := shiftedVisitsInf p M W δ J
      let c := minCycleCost p W
      let F := max 0 (min 1 ((δ - c) / (uniformCost p W - c)))
      (δ < c → E = ∅) ∧ dimH E ≤ ENNReal.ofReal F ∧ packingDim E ≤ ENNReal.ofReal F ∧
      F ≤ min 1 (δ / uniformCost p W)) := by
  have hc := fun m hm => (hu m hm).2
  have hdim := dimension_criteria hM hc
  refine ⟨circle_criterion hc, hdim.1, hdim.2, ?_⟩
  · intro hA d W δ J hd hw hw' hδ hJ
    exact shifted_upper hA hc hd hw hw' hδ.1 hJ

/-- For an infinite family of positive multipliers prime to p, signed-power
growth is equivalent to full weak convergence for all ergodic positive-entropy
laws invariant under multiplication by p, to the four dimension identities for
targets containing the zero word, and to the diagonal Hausdorff test.
The shifted bounds hold under signed-power growth. The finite prime support
result and ternary specialization use the rational unit equation theorem. -/
theorem signedPowerCriterion (p : ℕ) [Fact p.Prime] (M : Set ℕ)
    (hM : M.Infinite) (hu : ∀ m ∈ M, 0 < m ∧ Nat.Coprime m p) :
    let A := ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite
    let B := ∀ μ : ProbabilityMeasure (AddCircle (1 : ℝ)),
      Ergodic (timesMap p) μ.toMeasure → 0 < entropyBase p (timesMap p) μ →
      Tendsto (fun m => timesPushforward m μ)
        (atTop ⊓ principal M) (𝓝 circleLebesgue)
    let C := ∀ (d : ℕ) (W : Set (Fin d → Fin p)) (δ : ℝ),
      1 ≤ d → W.Nonempty → W ≠ Set.univ → (fun _ => 0) ∈ W → δ ∈ Set.Icc 0 1 →
      ∀ E ∈ ({visitsInf p M W δ, visitsAll p M W δ} : Set (Set (PadicInt p))),
        dimH E = ENNReal.ofReal (min 1 (δ / uniformCost p W)) ∧
        packingDim E = ENNReal.ofReal (min 1 (δ / uniformCost p W))
    (A ↔ B) ∧ (A ↔ C) ∧
    (A ↔ ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      dimH (visitsInf p M (diagonalPairs p) δ) ≤
        ENNReal.ofReal (min 1 (δ / uniformCost p (diagonalPairs p)))) ∧
    (A → ∀ (d : ℕ) (W : Set (Fin d → Fin p)) (δ : ℝ) (J : ℕ → Set (PadicInt p)),
      1 ≤ d → W.Nonempty → W ≠ Set.univ → δ ∈ Set.Icc 0 1 →
      (∀ m ∈ M, packingDim (J m) = 0) →
      let E := shiftedVisitsInf p M W δ J
      let c := minCycleCost p W
      let F := max 0 (min 1 ((δ - c) / (uniformCost p W - c)))
      (δ < c → E = ∅) ∧ dimH E ≤ ENNReal.ofReal F ∧ packingDim E ≤ ENNReal.ofReal F ∧
      F ≤ min 1 (δ / uniformCost p W)) ∧
    ((∃ S : Finset ℕ, p ∉ S ∧ (∀ q ∈ S, Nat.Prime q) ∧
        ∀ m ∈ M, ∀ q : ℕ, Nat.Prime q → q ∣ m → q ∈ S) →
      A ∧ ∀ (d : ℕ) (W : Set (Fin d → Fin p)) (δ : ℝ),
        1 ≤ d → W.Nonempty → W ≠ Set.univ → δ ∈ Set.Icc 0 1 →
        let c := minCycleCost p W
        let F := max 0 (min 1 ((δ - c) / (uniformCost p W - c)))
        dimH (visitsInf p M W δ) = ENNReal.ofReal F ∧
        packingDim (visitsInf p M W δ) = ENNReal.ofReal F) ∧
    (∀ δ ∈ Set.Icc (0 : ℝ) 1,
      let P := Set.range (fun n : ℕ => (2 : ℕ) ^ n)
      let W : Set (Fin 1 → Fin 3) := {w | w 0 ≠ 2}
      ∀ E ∈ ({visitsInf 3 P W δ, visitsAll 3 P W δ} : Set (Set (PadicInt 3))),
        dimH E = ENNReal.ofReal (min 1 (3 * δ)) ∧
        packingDim E = ENNReal.ofReal (min 1 (3 * δ))) := by
  have hfin := rational_unit_finiteness
  have esc {q : ℕ} [Fact q.Prime] {N : Set ℕ}
      (hn : ∀ m ∈ N, 0 < m ∧ Nat.Coprime m q) (S : Finset ℕ)
      (hs : ∀ m ∈ N, ∀ r : ℕ, r.Prime → r ∣ m → r ∈ S) :
      ∀ D R : ℕ, 0 < D → 1 ≤ R →
        {m ∈ N | signedPowerWeight q (↑(D * m) : ℤ) ≤ R}.Finite := by
    intro D R hd _
    by_contra hbad
    obtain ⟨n,G,a,hh⟩ := unit_equation_obstruction hn S hs hd hbad
    exact hh (hfin n G a)
  have hc := fun m hm => (hu m hm).2
  have hdim := dimension_criteria hM hc
  refine ⟨circle_criterion hc, hdim.1, hdim.2, ?_, ?_, ?_⟩
  · intro hA d W δ J hd hw hw' hδ hJ
    exact shifted_upper hA hc hd hw hw' hδ.1 hJ
  · rintro ⟨S,_,_,hs⟩
    have hA := esc hu S hs
    refine ⟨hA, ?_⟩
    intro d W δ hd hw hw' hδ
    exact support_dimension_of_escape hM hc hA S hs hd hw hw' hδ.1
  · apply ternary_of_escape
    apply esc _ {2}
    · rintro _ ⟨n,rfl⟩ q hq hd
      exact Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
    · rintro _ ⟨n,rfl⟩
      exact ⟨by positivity, (by decide : Nat.Coprime 2 3).pow_left n⟩

end SignedPowerCriterionEquidistributionPositiveEntropy
