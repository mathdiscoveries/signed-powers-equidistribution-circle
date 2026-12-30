/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Signed powers, circle dynamics and word frequencies

We use finite measurable labels for the partition definition of entropy.
On the p-adic side the scale indexed by N is reduction modulo p^N.
Both dimensions take values in the extended nonnegative reals.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology

/-- Least length of a signed sum of powers with natural exponents.
The indices are independent, so repetitions and the empty sum are allowed.
Copies of the signed zeroth power suffice to represent every integer. -/
def signedPowerWeight (p : ℕ) (n : ℤ) : ℕ :=
  sInf {r : ℕ | ∃ (e : Fin r → ℕ) (neg : Fin r → Bool),
    (∑ i, if neg i then -((p : ℤ) ^ e i) else (p : ℤ) ^ e i) = n}

/-- Multiplication by m on the additive quotient of the reals by the integers. -/
def timesMap (m : ℕ) (z : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) := m • z

/-- Distribution of the image under multiplication by m. -/
def timesPushforward (m : ℕ) (μ : ProbabilityMeasure (AddCircle (1 : ℝ))) :
    ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  μ.map (timesMap m)

/-- Normalized Haar measure on the circle of circumference one. -/
def circleLebesgue : ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  ⟨AddCircle.haarAddCircle, inferInstance⟩

/-- Kolmogorov–Sinai entropy in base p for an invariant probability.
Take the supremum over all finite Borel partitions represented by label maps.
For each partition take the infimum of the Shannon entropy per label of
successive blocks of every positive length. Zero mass contributes zero. -/
def entropyBase (p : ℕ) (T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (μ : ProbabilityMeasure (AddCircle (1 : ℝ))) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (f : AddCircle (1 : ℝ) → Fin k) (_ : Measurable f),
    ⨅ n : ℕ, ENNReal.ofReal
      ((∑ w : Fin (n + 1) → Fin k,
        let a := μ.toMeasure.real {z | (fun i : Fin (n + 1) => f (T^[i.val] z)) = w};
        -(a * Real.logb p a)) / (n + 1 : ℝ))

/-- Digit at position j, starting with the units digit. -/
def digit (p : ℕ) [hp : Fact p.Prime] (y : PadicInt p) (j : ℕ) : Fin p :=
  ⟨((PadicInt.toZModPow (j + 1) y).val / p ^ j) % p, Nat.mod_lt _ hp.out.pos⟩

/-- Upper frequency of forbidden overlapping words. Only starts whose whole
word fits in the first N digits count, and the denominator is N. -/
def upperCost (p : ℕ) [Fact p.Prime] {d : ℕ} (W : Set (Fin d → Fin p))
    (y : PadicInt p) : ℝ :=
  limsup (fun N : ℕ =>
    (((Finset.range (N + 1 - d)).filter fun j =>
      (fun i : Fin d => digit p y (j + i.val)) ∉ W).card : ℝ) / N) atTop

/-- Probability of a forbidden word under the uniform law on all d-letter words. -/
def uniformCost (p : ℕ) {d : ℕ} (W : Set (Fin d → Fin p)) : ℝ :=
  1 - (W.ncard : ℝ) / (p : ℝ) ^ d

/-- Infimum of mean costs of periodic sequences. The sequence repeats the first
n + 1 entries of w, with every cyclic start included even for short periods. -/
def minCycleCost (p : ℕ) {d : ℕ} (W : Set (Fin d → Fin p)) : ℝ :=
  sInf {a : ℝ | ∃ (n : ℕ) (w : ℕ → Fin p),
    a = (((Finset.range (n + 1)).filter fun j =>
      (fun i : Fin d => w ((j + i.val) % (n + 1))) ∉ W).card : ℝ) / (n + 1 : ℝ)}

/-- Equal consecutive digits, for the single Hausdorff dimension test. -/
def diagonalPairs (p : ℕ) : Set (Fin 2 → Fin p) := {w | w 0 = w 1}

/-- Points meeting the cost budget for infinitely many distinct multipliers. -/
def visitsInf (p : ℕ) [Fact p.Prime] (M : Set ℕ) {d : ℕ}
    (W : Set (Fin d → Fin p)) (δ : ℝ) : Set (PadicInt p) :=
  {x | {m ∈ M | upperCost p W ((m : PadicInt p) * x) ≤ δ}.Infinite}

/-- Points meeting the cost budget for every multiplier in M. -/
def visitsAll (p : ℕ) [Fact p.Prime] (M : Set ℕ) {d : ℕ}
    (W : Set (Fin d → Fin p)) (δ : ℝ) : Set (PadicInt p) :=
  {x | ∀ m ∈ M, upperCost p W ((m : PadicInt p) * x) ≤ δ}

/-- The shift can depend on the point and multiplier, within the fixed family J. -/
def shiftedVisitsInf (p : ℕ) [Fact p.Prime] (M : Set ℕ) {d : ℕ}
    (W : Set (Fin d → Fin p)) (δ : ℝ) (J : ℕ → Set (PadicInt p)) : Set (PadicInt p) :=
  {x | {m ∈ M | ∃ b ∈ J m, upperCost p W ((m : PadicInt p) * x + b) ≤ δ}.Infinite}

/-- Upper box dimension using occupied residue classes. The logarithm at
zero is zero, giving the empty set dimension zero. -/
def upperBoxDim {p : ℕ} [Fact p.Prime] (E : Set (PadicInt p)) : ℝ≥0∞ :=
  ENNReal.ofReal (limsup (fun N : ℕ =>
    Real.logb p ((PadicInt.toZModPow N '' E).ncard : ℝ) / N) atTop)

/-- Packing dimension by countable covers with arbitrary p-adic subsets.
Empty pieces allow finite covers as well. -/
def packingDim {p : ℕ} [Fact p.Prime] (E : Set (PadicInt p)) : ℝ≥0∞ :=
  ⨅ (V : ℕ → Set (PadicInt p)) (_ : E ⊆ ⋃ i, V i), ⨆ i, upperBoxDim (V i)

/-- The finiteness conclusion of Theorem 1.1 of Evertse, Schlickewei and Schmidt
for finitely generated subgroups of the complex torus in at least two variables.
Nondegeneracy excludes every nonempty vanishing subsum. -/
def complexUnitEquationFiniteness : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (Γ : Subgroup (Fin n → ℂˣ)), Γ.FG →
    ∀ a : Fin n → ℂ, (∀ i, a i ≠ 0) →
      {x : Fin n → ℂˣ | x ∈ Γ ∧ (∑ i, a i * (x i : ℂ)) = 1 ∧
        ∀ I : Finset (Fin n), I.Nonempty → (∑ i ∈ I, a i * (x i : ℂ)) ≠ 0}.Finite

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
  sorry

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
  sorry

end SignedPowerCriterionEquidistributionPositiveEntropy
