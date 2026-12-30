/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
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

end SignedPowerCriterionEquidistributionPositiveEntropy
