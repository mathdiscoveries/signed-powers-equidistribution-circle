/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Definitions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Periodic comparison for word costs

Close a prefix into a periodic sequence. At most d starts change, so
every upper frequency is at least the infimum of periodic means.
This gives the empty range of the shifted bound.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p d : ℕ} [hp : Fact p.Prime] {W : Set (Fin d → Fin p)}

omit hp in
theorem uniformCost_pos [NeZero p] (hW : W ≠ Set.univ) : 0 < uniformCost p W := by
  have hp0 : 0 < p := NeZero.pos p
  have h : W.ncard < p ^ d := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Set.ncard_lt_card hW
  unfold uniformCost
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast h))

omit hp in
theorem uniformCost_lt_one [NeZero p] (hW : W.Nonempty) : uniformCost p W < 1 := by
  have hp0 : 0 < p := NeZero.pos p
  have : 0 < W.ncard := (Set.ncard_pos (Set.toFinite W)).mpr hW
  exact sub_lt_self _ (by positivity)

omit hp in
theorem cycle_le (W : Set (Fin d → Fin p)) (n : ℕ) (w : ℕ → Fin p) :
    minCycleCost p W ≤
      (((Finset.range (n + 1)).filter fun j =>
        (fun i : Fin d => w ((j + i.val) % (n + 1))) ∉ W).card : ℝ) / (n + 1 : ℝ) := by
  unfold minCycleCost
  refine csInf_le ?_ ⟨n, w, rfl⟩
  refine ⟨0, ?_⟩
  rintro a ⟨m, v, rfl⟩
  positivity

omit hp in
theorem cycle_nonneg [NeZero p] (W : Set (Fin d → Fin p)) : 0 ≤ minCycleCost p W := by
  apply le_csInf
  · exact ⟨_, 0, fun _ => 0, rfl⟩
  · rintro a ⟨m, v, rfl⟩
    positivity

omit hp in
theorem cycle_zero [NeZero p] (h : (fun _ => 0) ∈ W) : minCycleCost p W = 0 := by
  apply le_antisymm _ (cycle_nonneg W)
  simpa [h] using cycle_le W 0 (fun _ => 0)

omit hp in
/-- The starts lost at the right endpoint account for the whole comparison error. -/
theorem close_prefix (W : Set (Fin d → Fin p)) (w : ℕ → Fin p) {N : ℕ} (hN : 0 < N) :
    minCycleCost p W * N ≤
      (((Finset.range (N + 1 - d)).filter fun j =>
        (fun i : Fin d => w (j + i.val)) ∉ W).card : ℝ) + ↑(d - 1) := by
  let S := (Finset.range N).filter fun j =>
    (fun i : Fin d => w ((j + i.val) % N)) ∉ W
  let T := (Finset.range (N + 1 - d)).filter fun j =>
    (fun i : Fin d => w (j + i.val)) ∉ W
  have hsub : S ⊆ T ∪ Finset.Ico (N + 1 - d) N := by
    intro j hj
    obtain ⟨hj, hw⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hj
    by_cases h : j < N + 1 - d
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, ?_⟩
      have he (i : Fin d) : (j + i.val) % N = j + i.val := Nat.mod_eq_of_lt (by omega)
      simpa only [he] using hw
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨le_of_not_gt h, hj'⟩)
  have hc : S.card ≤ T.card + (d - 1) := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Nat.card_Ico]
    omega
  have hcy : minCycleCost p W ≤ (S.card : ℝ) / N := by
    cases N with
    | zero => omega
    | succ n => simpa [S] using cycle_le W n w
  exact ((le_div_iff₀ (by positivity)).mp hcy).trans (by exact_mod_cast hc)

theorem cycle_le_upperCost (hd : 1 ≤ d) (W : Set (Fin d → Fin p)) (y : PadicInt p) :
    minCycleCost p W ≤ upperCost p W y := by
  unfold upperCost
  apply le_limsup_of_le
  · refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (Finset.card_filter_le _ _).trans
      ((Finset.card_range _).le.trans (by omega))
  · intro b hb
    by_contra! h
    obtain ⟨N, hbN, hN, hbig⟩ := (hb.and ((eventually_gt_atTop 0).and
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop ((d : ℝ) / (minCycleCost p W - b)))))).exists
    have h₁ := (div_le_iff₀ (by positivity : (0 : ℝ) < N)).mp hbN
    have h₂ := (div_lt_iff₀ (sub_pos.mpr h)).mp hbig
    have h₃ := close_prefix W (digit p y) hN
    have h₄ : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
    linarith

theorem shifted_empty (hd : 1 ≤ d) {δ : ℝ} (hδ : δ < minCycleCost p W)
    (M : Set ℕ) (J : ℕ → Set (PadicInt p)) :
    shiftedVisitsInf p M W δ J = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨m, _, b, _, hb⟩ := Set.Infinite.nonempty hx
  exact hδ.not_ge ((cycle_le_upperCost hd W _).trans hb)

/-- Numerical comparison in the shifted upper bound. -/
theorem budget_le_uniform {δ c U : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hu : c < U) :
    max 0 (min 1 ((δ - c) / (U - c))) ≤ min 1 (δ / U) := by
  have hu' := hc.trans_lt hu
  refine max_le (le_min zero_le_one (by positivity)) (le_min (min_le_left _ _) ?_)
  rcases le_total U δ with h | h
  · exact (min_le_left _ _).trans ((one_le_div hu').mpr h)
  apply (min_le_right _ _).trans
  rw [div_le_div_iff₀ (sub_pos.mpr hu) hu']
  linarith [mul_le_mul_of_nonneg_left h hc]

end SignedPowerCriterionEquidistributionPositiveEntropy
