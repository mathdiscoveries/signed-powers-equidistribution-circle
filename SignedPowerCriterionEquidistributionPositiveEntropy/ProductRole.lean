/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Hybrid

/-!
# A single replacement in a product of tests

For every row use the M output positions starting at E. Group the terms
by the starting position of the input window being resampled. Only the
coefficients of later roles need to be common to all rows.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {N K r q : ℕ}

theorem shift_roles (M : ℕ) (D : Fin K → ℕ) (hD : ∀ i, D i + M ≤ N)
    (f : Fin K → ℕ → ℝ) :
    ∑ i, ∑ v ∈ range M, f i (D i + v) =
      ∑ j : Fin N, ∑ i ∈ univ.filter (fun i => D i ≤ j.val ∧ j.val < D i + M), f i j.val := by
  simp_rw [sum_filter]
  rw [sum_comm (s := (univ : Finset (Fin N)))]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (fun n => if D i ≤ n ∧ n < D i + M then f i n else 0),
    ← sum_filter]
  refine sum_bij' (fun v _ => D i + v) (fun j _ => j - D i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    intros
    simp_all only [mem_range, mem_filter]
    specialize hD i
    omega

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Fintype Ω] [Nonempty Ω] {w : Ω → ℝ}

theorem product_role (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (x : Ω → PadicInt p)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hK : 0 < K) (e : Fin K → Fin r → ℕ)
    (l : Fin r) (hq : 0 < q)
    (hg : ∀ i a b, a < b → e i b + q ≤ e i a)
    (hd : ∀ i i', i ≠ i' → ∀ a b c d, a < b → c < d →
      e i a - e i b ≠ e i' c - e i' d)
    (E M : ℕ) (hN : E+M+q ≤ N) (he : ∀ i b, e i b ≤ E)
    (a : Fin K → Fin r → PadicInt p) (ha : ∀ i b, l < b → a i b = a ⟨0,hK⟩ b)
    (φ : Fin K → Fin r → ZMod (p^q) → ℂ) (hφ : ∀ i b u, ‖φ i b u‖ ≤ 1) :
    (∑ i, ∑ v ∈ range M,
      let A := fun b => E - e i b + v
      ‖∑ t, (w t : ℂ) * (otherFactors w x A (a i) (φ i) l (x t) t *
        (φ i l (window (A l) q (a i l * x t)) -
          windowMean w x (A l) q (a i l) (φ i l) (x t)))‖) ≤
      2 * Real.sqrt (Real.log p) * (N * (K : ℝ)) *
        Real.sqrt (q * ρ * Real.logb p (Fintype.card (Fin r → ZMod (p^q))) +
          q / Real.sqrt (K * ρ ^ (Ioi l).card)) := by
  let D := fun i => E - e i l
  let T := fun j : Fin N => univ.filter (fun i => D i ≤ j.val ∧ j.val < D i + M)
  let A := fun i (n : ℕ) b => n + e i l - e i b
  let z := fun (j : Fin N) (t : Ω) b => window j.val q (a ⟨0,hK⟩ b * x t)
  let F := fun (j : Fin N) i (y : ZMod (p^j.val)) (u : ZMod (p^q)) (t : Ω) =>
    otherFactors w x (A i j.val) (a i) (φ i) l y.val t *
      φ i l (window j.val q (a i l * (y.val : PadicInt p)) + PadicInt.toZModPow q (a i l) * u)
  have ht (j : Fin N) (i) (hi : i ∈ T j) : j.val + e i l + q ≤ N := by
    have h := (mem_filter.mp hi).2.2
    dsimp [D] at h
    have := he i l
    omega
  have hf (j : Fin N) (i) (_ : i ∈ T j) (y u t) : ‖F j i y u t‖ ≤ 1 := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hφ _ _ _)).trans
      (otherFactors_norm hw hs _ _ _ _ (hφ i) _ _ _)
  have hu (j : Fin N) (i) (hi : i ∈ T j) (t s : Ω)
      (h : ∀ b : Fin r, l < b → ∀ v : Fin N, v.val = j.val + e i l - e i b → z v t = z v s)
      (y u) : F j i y u t = F j i y u s := by
    unfold F
    congr 1
    apply prod_congr rfl
    intro b hb
    split
    · rfl
    · have hbl := (mem_erase.mp hb).1
      have hl : l < b := by omega
      have hn := ht j i hi
      have hx := congrFun (h b hl ⟨A i j.val b, by unfold A; omega⟩ rfl) b
      dsimp only [z] at hx
      rw [ha i b hl, hx]
  have hb := observed_role hw hs x z hρ hρ' hK e l hq hg hd T ht F hf hu
  let g := fun i n =>
    ‖∑ t, (w t : ℂ) * (otherFactors w x (A i n) (a i) (φ i) l (x t) t *
        (φ i l (window (A i n l) q (a i l * x t)) -
          windowMean w x (A i n l) q (a i l) (φ i l) (x t)))‖
  refine le_trans (le_of_eq ?_) hb
  calc
    _ = ∑ i, ∑ v ∈ range M, g i (D i + v) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro v _
      have hA : A i (D i + v) = fun b => E - e i b + v := by
        ext b
        have := he i b
        have := he i l
        dsimp [A, D]
        omega
      dsimp only [g]
      rw [hA]
    _ = _ := by
      rw [shift_roles (N := N) M D (fun i => by dsimp [D]; omega)]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      have hj : ∀ b, b < l → A i j.val b ≤ j.val := by
        intro b h
        have := hg i b l h
        unfold A
        omega
      exact congrArg norm (hybrid_step hw x (A i j.val) (a i) (φ i) l
        (by dsimp [A]; omega) hj).symm

end SignedPowerCriterionEquidistributionPositiveEntropy
