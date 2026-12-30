/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.WindowCount

/-!
# Cost of a polynomial test along one multiplier

Uniform continuity absorbs the carry error for a sufficiently long window.
Both approximation errors are charged once per translated window.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset
variable {p d T N M E q r : ℕ} [hp : Fact p.Prime]

theorem carry_scale (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (g : C(UnitAddCircle, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ z z' : UnitAddCircle,
      dist z z' ≤ (r : ℝ) / (p : ℝ)^q → (g z').re ≤ (g z).re + ε := by
  obtain ⟨δ,hδ,hg⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) ε hε
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have ht : Tendsto (fun q : ℕ => (r : ℝ) / (p : ℝ)^q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp')
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with q hq
  intro z z' hz
  have hd := hg (lt_of_le_of_lt hz hq)
  rw [dist_eq_norm] at hd
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd.le)).1
  rw [Complex.sub_re] at h
  linarith

theorem row_cost {W : Set (Fin d → Fin p)} (hT : d ≤ T)
    (hq : T ≤ q) (hE : E+M+q ≤ N) (hn : 0 < N)
    (e : Fin r → ℕ) (he : ∀ i, e i ≤ E) (a : Fin r → PadicInt p)
    (m x b : PadicInt p) (hm : m = ∑ i, (p : PadicInt p)^(e i) * a i)
    (g : C(UnitAddCircle, ℂ)) {ε : ℝ}
    (hc : ∀ z z' : UnitAddCircle, dist z z' ≤ (r : ℝ) / (p : ℝ)^q →
      (g z').re ≤ (g z).re + ε)
    (hg : ∀ (j k : ℕ) (y : PadicInt p),
      (g (ZMod.toAddCircle (window j (k+T) y))).re ≤ cellCost W T (window (j+k) T y) + ε) :
    ∑ v ∈ range M, (g (ZMod.toAddCircle (window (E+v) q b) +
      ∑ i, ZMod.toAddCircle (window (E-e i+v) q (a i*x)))).re ≤
      N * prefixCost W N (m*x+b) + M * (2*ε) := by
  have h := window_count (M := M) (A := E+(q-T)) W hT (by omega) hn (m*x+b)
  refine le_trans ?_ (add_le_add_left h _)
  rw [show (M : ℝ) * (2*ε) = ∑ _v ∈ range M, 2*ε by simp, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have he' : ∀ i, E+v-e i = E-e i+v := fun i => by have := he i; omega
  have herr := modular_error (E+v) q e (fun i => by have := he i; omega) a m x b hm
  simp only [he', Fintype.card_fin] at herr
  have hf := hg (E+v) (q-T) (m*x+b)
  rw [Nat.sub_add_cancel hq, show E+v+(q-T) = E+(q-T)+v by omega] at hf
  exact (hc _ _ herr).trans (by linarith)
end SignedPowerCriterionEquidistributionPositiveEntropy
