/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Dimension
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting possible intercepts

For a fixed list of multipliers, allowing each intercept to vary in a
piece of small upper box dimension costs at most the sum of the
dimension allowances. The finite bound for fixed intercepts must be
uniform in the intercepts, including the cutoff in the prefix length.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


variable {p k : ℕ} [hp : Fact p.Prime] {s ζ : ℝ}

private theorem upper_counts {E : Set (PadicInt p)}
    (h : upperBoxDim E < ENNReal.ofReal ζ) :
    ∀ᶠ n : ℕ in atTop, ((PadicInt.toZModPow n '' E).ncard : ℝ) ≤
      (p : ℝ) ^ (ζ * n) := by
  have hz := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  have hl := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hz.le, upperBoxDim, ENNReal.toReal_ofReal'] at hl
  have he := eventually_lt_of_limsup_lt ((le_max_left _ _).trans_lt hl)
    (isBoundedUnder_of_eventually_le (boxBound E))
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn0
  rcases Nat.eq_zero_or_pos (PadicInt.toZModPow n '' E).ncard with h0 | h0
  · rw [h0, Nat.cast_zero]
    positivity
  exact ((Real.logb_lt_iff_lt_rpow (by exact_mod_cast hp.out.one_lt : 1 < (p : ℝ))
    (Nat.cast_pos.mpr h0)).mp ((div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp hn)).le

theorem box_of_counts {E : Set (PadicInt p)} (hs : 0 ≤ s)
    (h : ∀ᶠ n : ℕ in atTop, ((PadicInt.toZModPow n '' E).ncard : ℝ) ≤
      (p : ℝ) ^ (s * n)) : upperBoxDim E ≤ ENNReal.ofReal s := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  apply ENNReal.ofReal_le_ofReal
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) ?_) ?_
  · intro n
    apply div_nonneg _ (by positivity)
    rcases Nat.eq_zero_or_pos (PadicInt.toZModPow n '' E).ncard with h0|h0
    · simp [h0]
    exact Real.logb_nonneg hp1 (by exact_mod_cast h0)
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
  rcases Nat.eq_zero_or_pos (PadicInt.toZModPow n '' E).ncard with h0 | h0
  · simpa [h0] using hs
  exact (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
    ((Real.logb_le_iff_le_rpow hp1 (Nat.cast_pos.mpr h0)).mpr hn)

private theorem count_union {n : ℕ} (V : Fin k → Set (PadicInt p))
    (hV : ∀ i, ((PadicInt.toZModPow n '' V i).ncard : ℝ) ≤ (p : ℝ) ^ (ζ * n))
    (P : Fin k → PadicInt p → PadicInt p → Prop)
    (hc : ∀ i b b' x, PadicInt.toZModPow n b = PadicInt.toZModPow n b' →
      P i b x → P i b' x)
    (h : ∀ b : Fin k → PadicInt p,
      ((PadicInt.toZModPow n '' {x | ∀ i, P i (b i) x}).ncard : ℝ) ≤ (p : ℝ) ^ (s * n))
    {E : Set (PadicInt p)} (hE : ∀ x ∈ E, ∀ i, ∃ b ∈ V i, P i b x) :
    ((PadicInt.toZModPow n '' E).ncard : ℝ) ≤ (p : ℝ) ^ ((k * ζ + s) * n) := by
  let R := PadicInt.toZModPow (p := p) n
  let T := fun i => R '' V i
  have rep : ∀ i, ∀ a : T i, ∃ b, R b = a.val := by
    intro i a
    obtain ⟨b,_,hb⟩ := a.property
    exact ⟨b,hb⟩
  choose b hb using rep
  let A := (i : Fin k) → T i
  let X := fun a : A => R '' {x | ∀ i, P i (b i (a i)) x}
  have hsub : R '' E ⊆ ⋃ a, X a := by
    rintro _ ⟨x,hx,rfl⟩
    choose c hv ht using hE x hx
    let a : A := fun i => ⟨R (c i), c i, hv i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨a,x,fun i => hc i _ _ x (hb i (a i)).symm (ht i),rfl⟩
  have hcard : (Fintype.card A : ℝ) ≤ (p : ℝ) ^ (k * ζ * n) := by
    unfold A
    rw [Fintype.card_pi, Nat.cast_prod]
    calc
      _ ≤ ∏ _ : Fin k, (p : ℝ) ^ (ζ * n) := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro i _
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact hV i
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_mul_natCast (by positivity)]
        ring_nf
  calc
    _ ≤ ((∑ a : A, (X a).ncard : ℕ) : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard hsub).trans (Set.ncard_iUnion_le_of_fintype X)
    _ ≤ ∑ _ : A, (p : ℝ) ^ (s * n) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun a _ => h (fun i => b i (a i))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul,
        Real.rpow_add (Nat.cast_pos.mpr hp.out.pos : 0 < (p : ℝ))]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- In the countable cover argument the cutoff may depend on the list,
but the count at each level must hold for every choice of intercepts. -/
theorem packing_of_lists {E : Set (PadicInt p)} (J : ℕ → Set (PadicInt p))
    (hJ : ∀ m, packingDim (J m) = 0)
    (P : ℕ → ℕ → PadicInt p → PadicInt p → Prop)
    (hc : ∀ n m b b' x, PadicInt.toZModPow n b = PadicInt.toZModPow n b' →
      P n m b x → P n m b' x) (hs : 0 ≤ s)
    (h : ∀ x ∈ E, ∃ m : Fin k → ℕ,
      (∀ᶠ n : ℕ in atTop, ∀ b : Fin k → PadicInt p,
        ((PadicInt.toZModPow n '' {y | ∀ i, P n (m i) (b i) y}).ncard : ℝ) ≤
          (p : ℝ) ^ (s * n)) ∧
      (∀ i, ∃ b ∈ J (m i), ∀ᶠ n in atTop, P n (m i) b x)) :
    packingDim E ≤ ENNReal.ofReal s := by
  have bound : ∀ ζ : ℝ, 0 < ζ → packingDim E ≤ ENNReal.ofReal (k * ζ + s) := by
    intro ζ hz
    have cover : ∀ m, ∃ V : ℕ → Set (PadicInt p), J m ⊆ ⋃ i, V i ∧
        ∀ i, upperBoxDim (V i) < ENNReal.ofReal ζ := by
      intro m
      have hh : packingDim (J m) < ENNReal.ofReal ζ := by
        rw [hJ]
        exact ENNReal.ofReal_pos.mpr hz
      obtain ⟨V, hv⟩ := iInf_lt_iff.mp hh
      obtain ⟨hhv, hv⟩ := iInf_lt_iff.mp hv
      exact ⟨V, hhv, fun i => (le_iSup (fun j => upperBoxDim (V j)) i).trans_lt hv⟩
    choose V hv hv' using cover
    let good := fun m : Fin k → ℕ => ∀ᶠ n : ℕ in atTop, ∀ b : Fin k → PadicInt p,
      ((PadicInt.toZModPow n '' {y | ∀ i, P n (m i) (b i) y}).ncard : ℝ) ≤
        (p : ℝ) ^ (s * n)
    let G := fun (m a : Fin k → ℕ) (l : ℕ) =>
      {x | good m ∧ ∀ n ≥ l, ∀ i, ∃ b ∈ V (m i) (a i), P n (m i) b x}
    let I := (Fin k → ℕ) × (Fin k → ℕ) × ℕ
    obtain ⟨f,hf⟩ := exists_surjective_nat I
    let U := fun j => G (f j).1 (f j).2.1 (f j).2.2
    have hu : E ⊆ ⋃ j, U j := by
      intro x hx
      obtain ⟨m,hm,hx'⟩ := h x hx
      choose b hb hb' using hx'
      choose a ha using fun i => Set.mem_iUnion.mp (hv (m i) (hb i))
      obtain ⟨l,hl⟩ := eventually_atTop.1 (eventually_all.2 hb')
      obtain ⟨j,hj⟩ := hf (m,a,l)
      apply Set.mem_iUnion.mpr
      refine ⟨j, ?_⟩
      unfold U
      rw [hj]
      exact ⟨hm,fun n hn i => ⟨b i,ha i,hl n hn i⟩⟩
    refine iInf_le_of_le U (iInf_le_of_le hu (iSup_le fun j => ?_))
    let m := (f j).1
    let a := (f j).2.1
    have hvv := eventually_all.2 fun i => upper_counts (hv' (m i) (a i))
    apply box_of_counts (by positivity)
    by_cases hg : good m
    · filter_upwards [hvv, hg, eventually_ge_atTop (f j).2.2] with n hn hg' hn'
      exact count_union (fun i => V (m i) (a i)) hn (fun i => P n (m i))
        (fun i => hc n (m i)) hg' (fun x hx => hx.2 n hn')
    have empty : U j = ∅ := Set.eq_empty_of_forall_notMem fun _ hx => hg hx.1
    filter_upwards with n
    rw [empty,Set.image_empty,Set.ncard_empty,Nat.cast_zero]
    positivity
  have ht : Tendsto (fun ζ : ℝ => ENNReal.ofReal (k * ζ + s)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal s)) := by
    have hh : Continuous (fun ζ : ℝ => ENNReal.ofReal (k * ζ + s)) := 
      ENNReal.continuous_ofReal.comp (show Continuous (fun ζ : ℝ => (k : ℝ) * ζ + s) by fun_prop)
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ζ hζ => bound ζ hζ)

end SignedPowerCriterionEquidistributionPositiveEntropy
