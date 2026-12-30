/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Counting
public import SignedPowerCriterionEquidistributionPositiveEntropy.Prefix
public import SignedPowerCriterionEquidistributionPositiveEntropy.Selection

/-!
# From fixed intercept counts to the shifted packing estimate

The exceptional set is covered by groups indexed by a list, a common
cutoff and a tuple of indices for the intercept covers. Each successful
point provides the infinite set on which to apply arithmetic selection.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p d : ℕ} [hp : Fact p.Prime] {W : Set (Fin d → Fin p)} {δ η s : ℝ}
  {M : Set ℕ}

/-- The cost through the first n digits, including precisely the complete words. -/
def prefixCost (W : Set (Fin d → Fin p)) (n : ℕ) (y : PadicInt p) : ℝ :=
  (((Finset.range (n + 1 - d)).filter fun j =>
    (fun i : Fin d => digit p y (j + i.val)) ∉ W).card : ℝ) / n

theorem prefixCost_congr {x y : PadicInt p} {n : ℕ}
    (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) :
    prefixCost W n x = prefixCost W n y := by
  have he : ∀ j ∈ Finset.range (n+1-d),
      (fun i : Fin d => digit p x (j+i.val)) = (fun i : Fin d => digit p y (j+i.val)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    funext i
    exact digit_congr h _ (by omega)
  unfold prefixCost
  rw [Finset.filter_congr (s := Finset.range (n+1-d))
    (q := fun j => (fun i : Fin d => digit p y (j+i.val)) ∉ W)
    (fun j hj => by rw [he j hj])]

theorem eventual_cost {y : PadicInt p} (hd : 1 ≤ d) (h : upperCost p W y < η) :
    ∀ᶠ n in atTop, prefixCost W n y ≤ η := by
  refine (eventually_lt_of_limsup_lt h ?_).mono fun n hn => hn.le
  refine ⟨1, eventually_map.mpr ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast (Finset.card_filter_le _ _).trans
    ((Finset.card_range _).le.trans (by omega))

/-- Use the fixed-intercept estimate with a strict margin in the exponent.
The size and separation parameters can depend on that margin. -/
theorem shifted_of_counts
    (hA : ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite)
    (hu : ∀ m ∈ M, Nat.Coprime m p) (hd : 1 ≤ d)
    {J : ℕ → Set (PadicInt p)} (hJ : ∀ m ∈ M, packingDim (J m) = 0)
    (hη : δ < η) (hs : 0 ≤ s) (r q k : ℕ)
    (hcount : ∀ (m : Fin k → ℕ) (a : Fin r → PadicInt p) (v : Fin k → PadicInt p)
      (e : Fin k → Fin (r+1) → ℕ), Function.Injective m → (∀ i, IsUnit (a i)) →
      (∀ i, m i ∈ M ∧ IsUnit (v i) ∧
        (∑ j, (Fin.cons (v i) a : Fin (r+1) → PadicInt p) j * (p : PadicInt p) ^ e i j)
          = m i ∧ e i (Fin.last r) = 0) →
      (∀ i j l, j < l → e i l + q ≤ e i j) →
      (∀ i i', i ≠ i' → ∀ j l u w, j < l → u < w → e i j - e i l ≠ e i' u - e i' w) →
      ∀ᶠ n : ℕ in atTop, ∀ b : Fin k → PadicInt p,
        ((PadicInt.toZModPow n '' {x | ∀ i,
          prefixCost W n ((m i : PadicInt p) * x + b i) ≤ η}).ncard : ℝ) ≤
            (p : ℝ) ^ (s * n)) :
    packingDim (shiftedVisitsInf p M W δ J) ≤ ENNReal.ofReal s := by
  let V := fun m => if m ∈ M then J m else ∅
  have hv : ∀ m, packingDim (V m) = 0 := by
    intro m
    unfold V
    split
    · exact hJ m ‹_›
    · exact packing_empty
  refine packing_of_lists (k := k) V hv
    (fun n m b x => prefixCost W n ((m : PadicInt p) * x + b) ≤ η) ?_ hs ?_
  · intro n m b b' x hb hx
    rw [← prefixCost_congr (x := (m : PadicInt p) * x + b)
      (y := (m : PadicInt p) * x + b') (n := n) (by rw [map_add,map_add,hb])]
    exact hx
  intro x hx
  let N := {m ∈ M | ∃ b ∈ J m, upperCost p W ((m : PadicInt p) * x + b) ≤ δ}
  obtain ⟨S,a,v,e,hS,ha,hm,he⟩ := selection hA hu (show N ⊆ M from fun _ h => h.1) hx r q k
  let f := S.equivFinOfCardEq hS
  let m := fun i => (f.symm i).val
  have hi : Function.Injective m := Subtype.val_injective.comp f.symm.injective
  have hmem : ∀ i, m i ∈ S := fun i => (f.symm i).property
  have hh := fun i => hm _ (hmem i)
  refine ⟨m, hcount m a (v ∘ m) (e ∘ m) hi ha (fun i =>
    ⟨(hh i).1.1.1, (hh i).1.2⟩) (fun i => (hh i).2)
    (fun i j hij => he _ (hmem i) _ (hmem j) (hi.ne hij)), ?_⟩
  intro i
  obtain ⟨b,hb,hc⟩ := (hh i).1.1.2
  exact ⟨b,by simpa [V,(hh i).1.1.1] using hb, eventual_cost hd (hc.trans_lt hη)⟩

end SignedPowerCriterionEquidistributionPositiveEntropy
