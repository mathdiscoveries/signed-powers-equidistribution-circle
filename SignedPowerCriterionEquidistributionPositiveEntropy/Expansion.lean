/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Descent
public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Extraction of common coefficients

Along a free ultrafilter on the chosen family of multipliers, compactness
provides a limiting unit at each step. The common coefficient obstruction
excludes equality with that unit on a large set. Factoring the difference
then creates the next gap.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p : ℕ} [hp : Fact p.Prime] {M : Set ℕ} {u : Ultrafilter ℕ}

private theorem gap_step {r : ℕ} {e : Fin (r+1) → ℕ} {b g : ℕ}
    (he : ∀ i j, i < j → e j + b ≤ e i) (hg : b ≤ g) :
    let f : Fin (r+2) → ℕ := Fin.cons (e 0 + g) e
    ∀ i j, i < j → f j + b ≤ f i := by
  intro f i j
  refine Fin.cases ?_ (fun i => ?_) i
  · intro hj
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj.ne'
    have hk : e k ≤ e 0 := by
      by_cases h : k = 0
      · rw [h]
      exact (Nat.le_add_right _ b).trans (he 0 k (Fin.pos_of_ne_zero h))
    simpa [f] using Nat.add_le_add hk hg
  · intro hj
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt
      (lt_trans (Fin.succ_pos i) hj))
    simpa [f] using he i k (Fin.succ_lt_succ_iff.mp hj)

/-- Compactness replaces the diagonal subsequence in the selection lemma. -/
private theorem limit_unit (v : ℕ → PadicInt p)
    (hv : ∀ᶠ m in (u : Filter ℕ), IsUnit (v m)) :
    ∃ a : PadicInt p, IsUnit a ∧ Tendsto v (u : Filter ℕ) (𝓝 a) := by
  let a := (u.map v).lim
  have ht : Tendsto v (u : Filter ℕ) (𝓝 a) := (u.map v).le_nhds_lim
  refine ⟨a, PadicInt.isUnit_iff.mpr ?_, ht⟩
  exact tendsto_nhds_unique ht.norm (tendsto_const_nhds.congr'
    (hv.mono fun m hm => (PadicInt.isUnit_iff.mp hm).symm))

theorem common_expansion
    (hA : ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite)
    (hu : ∀ m ∈ M, Nat.Coprime m p)
    (hf : (u : Filter ℕ) ≤ cofinite) (hM : ∀ᶠ m in (u : Filter ℕ), m ∈ M) (r : ℕ) :
    ∃ (a : Fin r → PadicInt p) (v : ℕ → PadicInt p) (e : ℕ → Fin (r+1) → ℕ),
      (∀ i, IsUnit (a i)) ∧
      ∀ b : ℕ, ∀ᶠ m in (u : Filter ℕ), IsUnit (v m) ∧
        (∑ i, (Fin.cons (v m) a : Fin (r+1) → PadicInt p) i * (p : PadicInt p) ^ e m i) = m ∧
        e m (Fin.last r) = 0 ∧ ∀ i j, i < j → e m j + b ≤ e m i := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun m => m, fun _ _ => 0, (fun i => Fin.elim0 i), fun b => ?_⟩
    filter_upwards [hM] with m hm
    refine ⟨PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (hu m hm).symm),
      by simp, rfl, fun i j hij => ?_⟩
    omega
  | succ r ih =>
    obtain ⟨a,v,e,ha,he⟩ := ih
    obtain ⟨c,hc,ht⟩ := limit_unit v ((he 0).mono fun m hm => hm.1)
    have hb := common_rows_finite hA (Fin.cons c a : Fin (r+1) → PadicInt p)
    let z (m : ℕ) := v m - c
    let w (m : ℕ) : PadicInt p :=
      if h : z m ≠ 0 then (PadicInt.unitCoeff h : PadicInt p) else 1
    refine ⟨Fin.cons c a, w, fun m => Fin.cons (e m 0 + (z m).valuation) (e m),
      Fin.cases hc (fun i => by simpa using ha i), fun b => ?_⟩
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
    have hball := ht.eventually (Metric.ball_mem_nhds c
      (by positivity : 0 < (p : ℝ) ^ (-(b : ℤ))))
    filter_upwards [he b, hM, hf hb.compl_mem_cofinite, hball] with m hm hmM hbad hdist
    have hz : z m ≠ 0 := by
      intro h
      have heq := sub_eq_zero.mp h
      exact hbad ⟨hmM, e m, heq ▸ hm.2.1⟩
    rw [dist_eq_norm] at hdist
    have hg := (PadicInt.norm_le_pow_iff_le_valuation _ hz b).mp hdist.le
    have hw : w m * (p : PadicInt p) ^ (z m).valuation = v m - c := by
      simp only [w, dite_eq_left hz]
      exact (PadicInt.unitCoeff_spec hz).symm
    refine ⟨by simp [w, hz], ?_, ?_, gap_step hm.2.2.2 hg⟩
    · rw [← hm.2.1, Fin.sum_univ_succ, Fin.sum_univ_succ (n := r), Fin.sum_univ_succ (n := r)]
      simp only [Fin.cons_zero, Fin.cons_succ, pow_add]
      linear_combination (p : PadicInt p) ^ e m 0 * hw
    · rw [Fin.cons_last]
      exact hm.2.2.1

end SignedPowerCriterionEquidistributionPositiveEntropy
