/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Observed
public import SignedPowerCriterionEquidistributionPositiveEntropy.WindowInfo
public import SignedPowerCriterionEquidistributionPositiveEntropy.Tuples

/-!
# Resampling a role in a family of separated rows

The test for a position may depend on the actual prefix, the window
being replaced, and observations at the later positions in its row.
The later observations are taken from one common vector of finite
random variables, regardless of the row.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {Ω β : Type} [Fintype Ω] [Fintype β] {p : ℕ} [hp : Fact p.Prime]
    {w : Ω → ℝ}

theorem replace_window [Nonempty Ω] (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (j q : ℕ) (u : Ω → β)
    (F : ZMod (p^j) → ZMod (p^q) → Ω → ℂ)
    (hf : ∀ a b i, ‖F a b i‖ ≤ 1)
    (hu : ∀ i k, u i = u k → ∀ a b, F a b i = F a b k) :
    let f := fun i => PadicInt.toZModPow j (x i)
    let g := fun i => window j q (x i)
    ‖(∑ i, (w i : ℂ) * F (f i) (g i) i) -
      ∑ i, (w i : ℂ) * ∑ b, (labelMass (givenLabel w f (f i)) g b : ℂ) * F (f i) b i‖ ≤
    2 * Real.sqrt (Real.log p * windowInfo w x j q u) := by
  intro f g
  let φ := fun a (z : ZMod (p^q) × β) => F a z.1 (Function.invFun u z.2)
  have he (a b i) : φ a (b,u i) = F a b i :=
    hu _ _ (Function.invFun_eq ⟨i,rfl⟩) a b
  have h := replace_observation (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p) hw hs
    f g u φ (fun _ _ => hf _ _ _)
  simp_rw [he] at h
  rw [window_info_eq, ← exchange_drop]
  exact h

variable {N r K q : ℕ}

theorem observed_role [Nonempty Ω] (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : Ω → PadicInt p) (z : Fin N → Ω → β)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hK : 0 < K) (e : Fin K → Fin r → ℕ) (l : Fin r) (hq : 0 < q)
    (hg : ∀ i a b, a < b → e i b + q ≤ e i a)
    (hd : ∀ i i', i ≠ i' → ∀ a b c d, a < b → c < d →
      e i a - e i b ≠ e i' c - e i' d)
    (T : Fin N → Finset (Fin K))
    (ht : ∀ j, ∀ i ∈ T j, j.val + e i l + q ≤ N)
    (F : (j : Fin N) → Fin K → ZMod (p^j.val) → ZMod (p^q) → Ω → ℂ)
    (hf : ∀ j, ∀ i ∈ T j, ∀ a b t, ‖F j i a b t‖ ≤ 1)
    (hu : ∀ j, ∀ i ∈ T j, ∀ t s,
      (∀ b : Fin r, l < b → ∀ v : Fin N, v.val = j.val + e i l - e i b → z v t = z v s) →
      ∀ a b, F j i a b t = F j i a b s) :
    (∑ j, ∑ i ∈ T j,
      let f := fun t => PadicInt.toZModPow j.val (x t)
      let g := fun t => window j.val q (x t)
      ‖(∑ t, (w t : ℂ) * F j i (f t) (g t) t) -
        ∑ t, (w t : ℂ) * ∑ b, (labelMass (givenLabel w f (f t)) g b : ℂ) * F j i (f t) b t‖) ≤
      2 * Real.sqrt (Real.log p) * (N * (K : ℝ)) *
        Real.sqrt (q * ρ * Real.logb p (Fintype.card β) + q / Real.sqrt (K * ρ ^ (Ioi l).card)) := by
  let U := fun (S : Finset (Fin N)) (t : Ω) (v : S) => z v.val t
  let I := fun (j : Fin N) (S : Finset (Fin N)) => windowInfo w x j.val q (U S)
  refine separated_role_error hρ hρ' hK e l hq hg hd T ht I ?_
    (fun _ _ => window_info_bounds hw hs _ _ _ _) ?_ _ ?_
  · intro j S R hSR
    apply window_info_mono hw hs
    intro i k h
    exact funext fun v => congrFun h ⟨v.val, hSR v.property⟩
  · intro S
    exact window_info_sum hw hs x N q (U S) _ _ (by simp)
  · intro j i hi S hS
    refine replace_window hw hs x j.val q (U S) (F j i) (hf j i hi) ?_
    intro t s he
    apply hu j i hi t s
    exact fun b hb v hv => congrFun he ⟨v, (hS v).mpr ⟨b,hb,hv⟩⟩

end SignedPowerCriterionEquidistributionPositiveEntropy
