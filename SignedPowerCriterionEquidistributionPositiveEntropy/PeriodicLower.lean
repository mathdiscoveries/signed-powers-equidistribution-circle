/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.PeriodicBudget

/-!
# Lower bound for general words under finite prime support

Prescribe the preimage of an adjusted target on the gaps of a
quadratic schedule with both lengths scaled by the period. It suffices
to meet every visit constraint in the chosen infinite residue class.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Metric Finset

variable {p d k L ℓ A : ℕ} [hp : Fact p.Prime] {M : Set ℕ}
  {W : Set (Fin d → Fin p)} {δ V c : ℝ}

theorem periodic_rational (hu : ∀ m ∈ M, Nat.Coprime m p) (hd : 1 ≤ d)
    (hW : W ≠ Set.univ) (hk : 0 < k) (hL : k ≤ L)
    (hℓ : 0 < ℓ) (hkℓ : ℓ ∣ k) (hLℓ : ℓ ∣ L) (hc : 0 ≤ c)
    (hsum : ∑ j ∈ range ℓ, (if (fun i : Fin d => digit p (A : PadicInt p) ((j+i.val)%ℓ)) ∉ W
      then (1 : ℝ) else 0) ≤ c*ℓ)
    {y : PadicInt p} (hy : ∀ i, digit p y i = digit p y (i%ℓ))
    (ht : ∀ m ∈ M, ∃ T : ℕ, ∀ a ≤ m, ∀ j ≥ T, digit p ((m : PadicInt p)*y + a) j =
      digit p (A : PadicInt p) (j % ℓ))
    (hv : uniformCost p W < V) (hr : (k : ℝ)*V + c*↑(L-k) < L*δ) :
    ENNReal.ofReal ((k : ℝ)/L) ≤ dimH (visitsAll p M W δ) := by
  borelize (PadicInt p)
  let μ : Measure (PadicInt p) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  obtain ⟨σ, hs, hb, hpos, hgap⟩ := quadratic_schedule hk hL
  obtain ⟨f, hf, hf'⟩ := prescribed_code hs (digit p y)
  have hfix (x y : PadicInt p) (j : ℕ) (hj : j ∉ Set.range σ) :
      digit p (f x) j = digit p (f y) j := by rw [hf' x j hj, hf' y j hj]
  let A := f ⁻¹' visitsAll p M W δ
  have ha : ∀ᵐ x ∂μ, x ∈ A := by
    filter_upwards [ae_all_iff.mpr (fun m : M =>
      free_cost μ hs hf hfix (hu m m.property) hd W)] with x hx
    intro m hm
    obtain ⟨z, hz, hread⟩ := hx ⟨m, hm⟩
    obtain ⟨T, hT⟩ := ht m hm
    exact periodic_budget hk hL hpos hgap hd hℓ hkℓ hLℓ hc hsum hy hT (hf' x) hread
      (hz.trans_lt hv) ((uniformCost_pos hW).trans hv).le hr
  have hdec (x y : PadicInt p) (n : ℕ)
      (h : PadicInt.toZModPow (L*n) (f x) = PadicInt.toZModPow (L*n) (f y)) :
      PadicInt.toZModPow (k*n) x = PadicInt.toZModPow (k*n) y := by
    apply congr_digits
    intro i hi
    rw [← hf x i, ← hf y i, digit_congr h (σ i) (hb n i hi)]
  exact (decoder_on_dimension hk (hk.trans_le hL) f hdec A (full_of_ae μ A ha).1).trans
    (dimH_mono (Set.image_preimage_subset _ _))

/-- Use one common slack for the two run costs. -/
private theorem slack {U b : ℝ} (hk : 0 < k) (hL : k ≤ L)
    (hr : (k : ℝ)*(U-b) < L*(δ-b)) :
    ∃ c V : ℝ, b < c ∧ U < V ∧ (k : ℝ)*V + c*↑(L-k) < L*δ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hk.trans_le hL
  obtain ⟨e, he, he'⟩ := exists_between
    (show 0 < ((L : ℝ)*(δ-b) - k*(U-b))/L from div_pos (sub_pos.mpr hr) hL')
  refine ⟨b+e, U+e, by linarith, by linarith, ?_⟩
  rw [Nat.cast_sub hL]
  linarith [(lt_div_iff₀ hL').mp he']

theorem finite_support_lower (hM : M.Infinite) (hu : ∀ m ∈ M, Nat.Coprime m p)
    (S : Finset ℕ) (hs : ∀ m ∈ M, ∀ q : ℕ, q.Prime → q ∣ m → q ∈ S)
    (hd : 1 ≤ d) (hw : W.Nonempty) (hW : W ≠ Set.univ) (δ : ℝ) :
    let F := ENNReal.ofReal (max 0 (min 1 ((δ - minCycleCost p W) /
      (uniformCost p W - minCycleCost p W))))
    F ≤ dimH (visitsInf p M W δ) ∧ F ≤ packingDim (visitsInf p M W δ) := by
  intro F
  suffices h : F ≤ dimH (visitsInf p M W δ) from ⟨h, h.trans (dimH_le_packing _)⟩
  unfold F
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
  refine max_le bot_le ?_
  apply rational_approx (sub_pos.mpr (cycle_lt_uniform hd hw hW))
  intro k L hk hL hr
  obtain ⟨c, V, hc, hv, hbud⟩ := slack hk hL hr
  obtain ⟨ℓ, hl, hb, A, hA, hA', hdiv, hsum⟩ := adjusted_period hd W hc (S.sup id)
  obtain ⟨N, hN, hn, C, hC, hpre⟩ := common_preimage hl hM
    (fun m hm q hq hqm => lt_of_le_of_lt (Finset.le_sup (f := id) (hs m hm q hq hqm)) hb) hdiv
  obtain ⟨y, hy, ht⟩ := repeated_carries hl.pos hA hA' hC
  have hy' (i : ℕ) : digit p y i = digit p y (i%ℓ) := by
    rw [hy, hy (i%ℓ), Nat.mod_mod]
  have hscaled : (↑(k*ℓ) : ℝ)*V + c*↑(L*ℓ-k*ℓ) < ↑(L*ℓ)*δ := by
    rw [← Nat.sub_mul]
    push_cast
    linarith only [mul_lt_mul_of_pos_right hbud (by exact_mod_cast hl.pos : (0 : ℝ) < ℓ)]
  have hh := periodic_rational (fun m hm => hu m (hN hm)) hd hW
    (Nat.mul_pos hk hl.pos) (Nat.mul_le_mul_right ℓ hL)
    hl.pos (dvd_mul_left _ _) (dvd_mul_left _ _) ((cycle_nonneg W).trans hc.le)
    hsum hy' (fun m hm => ht m (hpre m hm)) hv hscaled
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by exact_mod_cast hl.ne_zero)] at hh
  refine hh.trans (dimH_mono ?_)
  intro x hx
  exact hn.mono (fun m hm => ⟨hN hm, hx m hm⟩)

end SignedPowerCriterionEquidistributionPositiveEntropy
