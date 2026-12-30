/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Position
public import SignedPowerCriterionEquidistributionPositiveEntropy.Residues
public import SignedPowerCriterionEquidistributionPositiveEntropy.Full

/-!
# Free digits separated by prescribed positions

Place the input digits along a strictly increasing sequence of positions.
For each multiplier prime to p, reading the product at the same positions
preserves Haar probability. This permits a single full-measure set of
inputs to supply the upper frequency bounds for all such multipliers.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p m : ℕ} [hp : Fact p.Prime]

theorem realize_digits (w : ℕ → Fin p) : ∃ y : PadicInt p, ∀ i, digit p y i = w i := by
  obtain ⟨y, hy⟩ := block_encoding (p := p) 1 (fun i => (w i).val) (by simp)
  have he (i : ℕ) : (PadicInt.toZModPow i y).val = ∑ j ∈ Finset.range i, p^j * (w j).val := by
    have h := hy i
    rw [one_mul] at h
    simpa only [one_mul] using h
  refine ⟨y, fun i => Fin.ext ?_⟩
  simp only [digit]
  rw [he (i+1), Finset.sum_range_succ, ← he i,
    Nat.add_mul_div_left _ _ (pow_pos hp.out.pos i), Nat.div_eq_of_lt (ZMod.val_lt _),
    zero_add, Nat.mod_eq_of_lt (w i).isLt]

theorem prescribed_code {σ : ℕ → ℕ} (hs : StrictMono σ) (w : ℕ → Fin p) :
    ∃ f : PadicInt p → PadicInt p, (∀ x i, digit p (f x) (σ i) = digit p x i) ∧
      ∀ x j, j ∉ Set.range σ → digit p (f x) j = w j := by
  choose f hf using fun x : PadicInt p => realize_digits
    (fun j => if j ∈ Set.range σ then digit p x (Function.invFun σ j) else w j)
  exact ⟨f, fun x i => by rw [hf, ite_eq_left (Set.mem_range_self _),
    Function.leftInverse_invFun hs.injective i], fun x j hj => by rw [hf, ite_eq_right hj]⟩

private theorem free_equivalence {σ : ℕ → ℕ} (hs : StrictMono σ)
    {f g : PadicInt p → PadicInt p} (hf : ∀ x i, digit p (f x) (σ i) = digit p x i)
    (hw : ∀ x y j, j ∉ Set.range σ → digit p (f x) j = digit p (f y) j)
    (hm : Nat.Coprime m p)
    (hg : ∀ x i, digit p (g x) i = digit p ((m : PadicInt p) * f x) (σ i))
    (n : ℕ) (x y : PadicInt p) :
    PadicInt.toZModPow n (g x) = PadicInt.toZModPow n (g y) ↔
      PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  induction n with
  | zero =>
    have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  | succ n ih =>
    have hl (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) :
        PadicInt.toZModPow (σ n) (f x) = PadicInt.toZModPow (σ n) (f y) := by
      apply congr_digits
      intro j hj
      by_cases hmem : j ∈ Set.range σ
      · obtain ⟨i, rfl⟩ := hmem
        rw [hf, hf, digit_congr h i (hs.lt_iff_lt.mp hj)]
      · exact hw _ _ _ hmem
    constructor
    · intro h
      have ht : PadicInt.toZModPow n (g x) = PadicInt.toZModPow n (g y) :=
        congr_digits _ _ _ fun i hi => digit_congr h i (by omega)
      have he := ih.mp ht
      have h1 : PadicInt.toZModPow (σ n+1) ((m : PadicInt p) * f x) =
          PadicInt.toZModPow (σ n+1) ((m : PadicInt p) * f y) := by
        apply congr_digits
        intro j hj
        rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hj'
        · rw [← hg, ← hg, digit_congr h n (Nat.lt_succ_self n)]
        · exact digit_congr (n := σ n) (by rw [map_mul, map_mul, hl he]) j hj'
      rw [map_mul, map_mul, map_natCast] at h1
      have h2 := ((ZMod.isUnit_iff_coprime m _).mpr (hm.pow_right _)).mul_left_cancel h1
      apply congr_digits
      intro i hi
      rw [← hf x i, ← hf y i, digit_congr h2 _ (Nat.lt_succ_of_le (hs.monotone (Nat.lt_succ_iff.mp hi)))]
    · intro h
      have h1 : PadicInt.toZModPow (σ n+1) (f x) = PadicInt.toZModPow (σ n+1) (f y) := by
        apply congr_digits
        intro j hj
        by_cases hmem : j ∈ Set.range σ
        · obtain ⟨i, rfl⟩ := hmem
          rw [hf, hf, digit_congr h i (Nat.lt_succ_of_le (hs.le_iff_le.mp (Nat.lt_succ_iff.mp hj)))]
        · exact hw _ _ _ hmem
      apply congr_digits
      intro i hi
      rw [hg, hg]
      exact digit_congr (n := σ n+1) (by rw [map_mul, map_mul, h1]) _
        (Nat.lt_succ_of_le (hs.monotone (Nat.lt_succ_iff.mp hi)))

theorem free_cost [MeasurableSpace (PadicInt p)] [BorelSpace (PadicInt p)]
    (μ : Measure (PadicInt p)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {σ : ℕ → ℕ} (hs : StrictMono σ)
    {f : PadicInt p → PadicInt p} (hf : ∀ x i, digit p (f x) (σ i) = digit p x i)
    (hw : ∀ x y j, j ∉ Set.range σ → digit p (f x) j = digit p (f y) j)
    (hm : Nat.Coprime m p) {d : ℕ} (hd : 1 ≤ d) (W : Set (Fin d → Fin p)) :
    ∀ᵐ x ∂μ, ∃ z : PadicInt p, upperCost p W z ≤ uniformCost p W ∧
      ∀ i, digit p z i = digit p ((m : PadicInt p) * f x) (σ i) := by
  choose g hg using fun x => realize_digits (fun i => digit p ((m : PadicInt p) * f x) (σ i))
  have h := preserves_residues μ g (free_equivalence hs hf hw hm hg)
  have hu : ∀ᵐ z ∂μ, upperCost p W z ≤ uniformCost p W := by
    simpa using ae_cost μ (Nat.coprime_one_left p) hd W
  filter_upwards [h.quasiMeasurePreserving.ae hu] with x hx
  exact ⟨g x, hx, hg x⟩

end SignedPowerCriterionEquidistributionPositiveEntropy
