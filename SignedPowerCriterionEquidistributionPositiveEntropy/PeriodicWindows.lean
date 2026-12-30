/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Adjustment
public import SignedPowerCriterionEquidistributionPositiveEntropy.Lower

/-!
# Counting windows with a periodic prescription

The free runs contribute their observed costs. Each prescribed run pays
a periodic mean, at most one incomplete period and two boundary strips
whose width depends on the multiplier and the word length.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

theorem periodic_count {k L C ℓ : ℕ} (hL : k ≤ L) (u v w : ℕ → ℝ)
    (hu : ∀ i, u i ≤ 1) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ n i, i+C ≤ k*(2*n+1) → u (L*n^2 + i) = v (k*n^2 + i))
    (hg : ∀ n i, C ≤ i → i+C ≤ (L-k)*(2*n+1) → u (L*n^2 + (k*(2*n+1)+i)) = w i)
    {c : ℝ} (hp : ∀ N : ℕ, ∑ i ∈ range N, w i ≤ c*N + ℓ)
    (n : ℕ) :
    ∑ i ∈ range (L*n^2), u i ≤ (∑ i ∈ range (k*n^2), v i) +
      c * (↑(L-k) : ℝ) * n^2 + n * (3 * (C : ℝ) + ℓ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he (a : ℕ) : a*(n+1)^2 = a*n^2 + a*(2*n+1) := by ring
    have hcut : L*(2*n+1) = k*(2*n+1) + (L-k)*(2*n+1) := by
      rw [← add_mul, Nat.add_sub_of_le hL]
    have h1 := end_loss (fun i => u (L*n^2+i)) (fun i => v (k*n^2+i)) (k*(2*n+1)) C
      (fun _ => hu _) (fun _ => hv _) (fun i hi => (hf n i hi).le)
    have h2 := compare_strips (fun i => u (L*n^2 + (k*(2*n+1)+i))) w ((L-k)*(2*n+1)) C
      (fun _ => hu _) hw (hg n)
    have h3 := hp ((L-k)*(2*n+1))
    push_cast at h3
    rw [he L, he k, sum_range_add, sum_range_add v, hcut, sum_range_add
      (fun i => u (L*n^2 + i)), Nat.cast_add, Nat.cast_one]
    linarith only [ih, h1, h2, h3]

variable {p d k L ℓ m T A : ℕ} [Fact p.Prime] {σ : ℕ → ℕ}
    {W : Set (Fin d → Fin p)} {x y z : PadicInt p} {c : ℝ}

theorem periodic_word_count (hL : k ≤ L)
    (hpos : ∀ n i, i < k*(2*n+1) → σ (k*n^2 + i) = L*n^2 + i)
    (hgap : ∀ n j, L*n^2 + k*(2*n+1) ≤ j → j < L*(n+1)^2 → j ∉ Set.range σ)
    (hℓ : 0 < ℓ) (hkℓ : ℓ ∣ k) (hLℓ : ℓ ∣ L) (hc : 0 ≤ c)
    (hs : ∑ j ∈ range ℓ, (if (fun i : Fin d => digit p (A : PadicInt p) ((j+i.val)%ℓ)) ∉ W
      then (1 : ℝ) else 0) ≤ c*ℓ)
    (hy : ∀ i, digit p y i = digit p y (i%ℓ))
    (ht : ∀ a ≤ m, ∀ j ≥ T, digit p ((m : PadicInt p)*y + a) j =
      digit p (A : PadicInt p) (j % ℓ))
    (hx : ∀ j, j ∉ Set.range σ → digit p x j = digit p y j)
    (hz : ∀ i, digit p z i = digit p ((m : PadicInt p) * x) (σ i)) (n : ℕ) :
    (∑ j ∈ range (L*n^2), if (fun i : Fin d => digit p ((m : PadicInt p)*x) (j+i.val)) ∉ W
        then (1 : ℝ) else 0) ≤
      (∑ j ∈ range (k*n^2), if (fun i : Fin d => digit p z (j+i.val)) ∉ W
        then (1 : ℝ) else 0) + c * (↑(L-k) : ℝ) * n^2 + n * (3 * (↑(T+d) : ℝ) + ℓ) := by
  let w := fun j => if (fun i : Fin d => digit p (A : PadicInt p) ((j+i.val)%ℓ)) ∉ W
    then (1 : ℝ) else 0
  refine periodic_count hL _ _ w (fun _ => by split <;> simp) (fun _ => by split <;> simp)
    (fun _ => by unfold w; split <;> simp) ?_ ?_
    (period_bound hℓ w (fun _ => by unfold w; split <;> simp)
      (fun _ => by simp [w, add_assoc, Nat.add_mod_left]) hc hs) n
  · intro t j hj
    have he : (fun i : Fin d => digit p ((m : PadicInt p)*x) (L*t^2+j+i.val)) =
        (fun i : Fin d => digit p z (k*t^2+j+i.val)) := by
      funext i
      rw [hz, add_assoc, add_assoc, hpos t (j+i.val) (by omega)]
    rw [he]
  · intro t j hj hj'
    let a := L*t^2 + k*(2*t+1)
    have ha : ℓ ∣ a := dvd_add (dvd_mul_of_dvd_left hLℓ _) (dvd_mul_of_dvd_left hkℓ _)
    have he : L*(t+1)^2 = a + (L-k)*(2*t+1) := by
      unfold a
      rw [add_assoc, ← add_mul, Nat.add_sub_of_le hL]
      ring
    obtain ⟨r, hr, hr'⟩ := prescribed_run m a ((L-k)*(2*t+1)) x y (by
      intro i hi
      rw [hx _ (hgap t _ (by unfold a; omega) (by rw [he]; omega)), hy (a+i),
        Nat.add_mod, Nat.mod_eq_zero_of_dvd ha, zero_add, Nat.mod_mod, ← hy i])
    have hword : (fun i : Fin d => digit p ((m : PadicInt p)*x)
        (L*t^2+(k*(2*t+1)+j)+i.val)) =
        fun i : Fin d => digit p (A : PadicInt p) ((j+i.val)%ℓ) := by
      funext i
      rw [show L*t^2+(k*(2*t+1)+j)+i.val = a+(j+i.val) by unfold a; omega,
        hr' _ (by omega), ht r hr _ (by omega)]
    rw [hword]

end SignedPowerCriterionEquidistributionPositiveEntropy
