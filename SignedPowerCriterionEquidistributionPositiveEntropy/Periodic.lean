/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Walk

/-!
# Attainment of the minimum periodic cost

A circular sequence of overlapping words can be read off from the first
letters. Taking whole words as states gives a finite search bound for the
period. Closing a prefix separately gives the finite-word estimate.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p d : ℕ} [hp : Fact p.Prime]

omit hp in
private theorem recover {n : ℕ} (hn : 0 < n) (v : ℕ → Fin (d+1) → Fin p)
    (hv : v n = v 0)
    (hr : ∀ j < n, ∀ i : Fin d, v j i.succ = v (j+1) i.castSucc)
    (j : ℕ) (hj : j < n) :
    (fun i : Fin (d+1) => v ((j + i.val) % n) 0) = v j := by
  have step (r : ℕ) (i : Fin d) :
      v (r%n) i.succ = v ((r+1)%n) i.castSucc := by
    rw [hr _ (Nat.mod_lt _ hn), ← Nat.mod_add_mod]
    have h := Nat.mod_lt r hn
    by_cases hh : r%n + 1 = n
    · rw [hh, hv, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (show r%n+1 < n by omega)]
  have h (k : ℕ) (hk : k < d+1) (r : ℕ) :
      v ((r+k)%n) 0 = v (r%n) ⟨k,hk⟩ := by
    induction k generalizing r with
    | zero => rfl
    | succ k ih =>
      let i : Fin d := ⟨k,by omega⟩
      change _ = v (r%n) i.succ
      rw [step, show r+k.succ = r+1+k by omega]
      exact ih (by omega) (r+1)
  funext i
  simpa only [Nat.mod_eq_of_lt hj] using h i.val i.isLt j

private theorem finite_min (W : Set (Fin (d+1) → Fin p))
    (K : ℕ) (hk : 0 < K) :
    let bad := fun n (w : ℕ → Fin p) => ((Finset.range n).filter fun j =>
      (fun i : Fin (d+1) => w ((j+i.val)%n)) ∉ W).card
    ∃ n : ℕ, 0 < n ∧ n ≤ K ∧ ∃ w : ℕ → Fin p,
      ∀ m : ℕ, 0 < m → m ≤ K → ∀ u : ℕ → Fin p,
        (bad n w : ℝ) / n ≤ (bad m u : ℝ) / m := by
  intro bad
  let S : Set (ℕ × ℕ) := {a | 0 < a.1 ∧ a.1 ≤ K ∧ ∃ w, a.2 = bad a.1 w}
  have hS : S.Finite := by
    apply ((Set.finite_Iic K).prod (Set.finite_Iic K)).subset
    rintro ⟨n,b⟩ ⟨_, hn, w, hw⟩
    change n ≤ K ∧ b ≤ K
    change b = bad n w at hw
    rw [hw]
    exact ⟨hn, (Finset.card_filter_le _ _).trans ((Finset.card_range _).le.trans hn)⟩
  have hs : S.Nonempty := ⟨(K, bad K (fun _ => 0)), hk, le_rfl, fun _ => 0, rfl⟩
  obtain ⟨⟨n,b⟩, ⟨hn,hn',w,hw⟩, hmin⟩ := Set.exists_min_image S
    (fun a => (a.2 : ℝ) / a.1) hS hs
  change b = bad n w at hw
  subst b
  exact ⟨n,hn,hn',w,fun m hm hm' u => hmin (m,bad m u) ⟨hm,hm',u,rfl⟩⟩

/-- Period attainment for the infimum used in the statement. -/
theorem cycle_attained (hd : 1 ≤ d) (W : Set (Fin d → Fin p)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ p^d ∧ ∃ w : ℕ → Fin p, minCycleCost p W =
      (((Finset.range n).filter fun j =>
        (fun i : Fin d => w ((j+i.val)%n)) ∉ W).card : ℝ) / n := by
  cases d with
  | zero => omega
  | succ d =>
    let K := Fintype.card (Fin (d+1) → Fin p)
    obtain ⟨n,hn,hn',w,hmin⟩ := finite_min W K Fintype.card_pos
    let c := (((Finset.range n).filter fun j =>
      (fun i : Fin (d+1) => w ((j+i.val)%n)) ∉ W).card : ℝ) / n
    refine ⟨n,hn,by simpa [K] using hn',w,le_antisymm ?_ ?_⟩
    · cases n with
      | zero => omega
      | succ n => simpa using cycle_le W n w
    change c ≤ _
    let R := fun a b : Fin (d+1) → Fin p => ∀ i : Fin d, a i.succ = b i.castSucc
    let f := fun a : Fin (d+1) → Fin p => if a ∉ W then (1:ℝ) else 0
    have hshort (m : ℕ) (hm : 0 < m) (hm' : m ≤ K) (v : ℕ → Fin (d+1) → Fin p)
        (hv : v m = v 0) (hr : ∀ j < m, R (v j) (v (j+1))) :
        c * m ≤ ∑ j ∈ Finset.range m, f (v j) := by
      have hh := (le_div_iff₀ (by positivity : (0:ℝ) < m)).mp
        (hmin m hm hm' (fun j => v j 0))
      refine hh.trans_eq ?_
      simp only [← Finset.sum_boole]
      exact Finset.sum_congr rfl fun j hj => by
        rw [recover hm v hv hr j (Finset.mem_range.mp hj)]
    unfold minCycleCost
    apply le_csInf
    · exact ⟨_, 0, fun _ => 0, rfl⟩
    rintro a ⟨m,u,rfl⟩
    let v := fun j : ℕ => fun i : Fin (d+1) => u ((j+i.val)%(m+1))
    have hv : v (m+1) = v 0 := by
      funext i
      simp [v, Nat.add_mod]
    have hr (j : ℕ) (_ : j < m+1) : R (v j) (v (j+1)) := by
      intro i
      simp only [v,Fin.val_succ,Fin.val_castSucc,show j+(i.val+1) = j+1+i.val by omega]
    have h := short_walk_bound R f c hshort (m+1) (by omega) v hv hr
    rw [le_div_iff₀ (by positivity)]
    simpa only [f,v,Finset.sum_boole,Nat.cast_add,Nat.cast_one] using h

/-- The lower estimate (9) on the mean of internal starts. -/
theorem internal_average (hd : 1 ≤ d) (W : Set (Fin d → Fin p)) (w : ℕ → Fin p)
    {N : ℕ} (hN : d ≤ N) :
    minCycleCost p W - ((p : ℝ)^(d-1) - 1) / ↑(N+1-d) ≤
      (((Finset.range (N+1-d)).filter fun j =>
        (fun i : Fin d => w (j+i.val)) ∉ W).card : ℝ) / ↑(N+1-d) := by
  have hpos : 0 < N+1-d := by omega
  have hm : (d-1 : ℕ) < p^(d-1) :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.out.two_le _)
  have hm' : ((d-1 : ℕ) : ℝ) + 1 ≤ (p : ℝ)^(d-1) := by exact_mod_cast hm
  have hc := close_prefix W w (show 0 < N by omega)
  have hle := mul_le_mul_of_nonneg_left
    (show ((N+1-d : ℕ) : ℝ) ≤ N by exact_mod_cast (show N+1-d ≤ N by omega))
    (cycle_nonneg W)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
  linarith

end SignedPowerCriterionEquidistributionPositiveEntropy
