/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Haar
public import Mathlib.Probability.UniformOn

/-!
# Distribution of finite digit strings

Congruence modulo a power of p is equivalent to equality of all digits
below that level. Multiplication by a positive integer coprime to p thus
permutes the cylinders of any fixed depth. This gives the product law on prefixes
under a translation invariant probability measure.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open ProbabilityTheory
variable {p : ℕ} [hp : Fact p.Prime]

theorem digit_congr {x y : PadicInt p} {n : ℕ} (h : PadicInt.toZModPow n x =
    PadicInt.toZModPow n y) (i : ℕ) (hi : i < n) : digit p x i = digit p y i := by
  apply Fin.ext
  simp only [digit]
  rw [← PadicInt.cast_toZModPow _ n hi x, ← PadicInt.cast_toZModPow _ n hi y, h]

theorem congr_digits (x y : PadicInt p) (n : ℕ) (h : ∀ i < n, digit p x i = digit p y i) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  induction n with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ n ih =>
    have hm := ih fun i hi => h i (by omega)
    have hv (z : PadicInt p) :
        (PadicInt.toZModPow (n+1) z).val =
          (PadicInt.toZModPow n z).val + p ^ n * (digit p z n).val := by
      have hb := (PadicInt.toZModPow (n+1) z).val_lt
      conv at hb => rhs; rw [pow_succ]
      have hl := (Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos n)).mpr
        (by rw [mul_comm]; exact hb : (PadicInt.toZModPow (n+1) z).val < p * p ^ n)
      unfold digit
      rw [← PadicInt.cast_toZModPow n (n+1) (by omega) z, ZMod.cast_eq_val, ZMod.val_natCast]
      simp only [Nat.mod_eq_of_lt hl, Nat.mod_add_div]
    apply ZMod.val_injective
    rw [hv, hv, hm, h n (by omega)]

section
variable [MeasurableSpace (PadicInt p)] [BorelSpace (PadicInt p)]
variable (μ : Measure (PadicInt p)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable {m : ℕ}

omit [MeasurableSpace (PadicInt p)] [BorelSpace (PadicInt p)] in
theorem prefix_fiber (hm : Nat.Coprime m p) (n : ℕ) (w : Fin n → Fin p) :
    ∃ a : ZMod (p ^ n), {x : PadicInt p | (fun i : Fin n => digit p (m * x) i.val) = w} =
      {x : PadicInt p | PadicInt.toZModPow n x = a} := by
  let f : ZMod (p ^ n) → Fin n → Fin p := fun a i => digit p ((m : PadicInt p) * (a.val : PadicInt p)) i.val
  have hinj : Function.Injective f := by
    intro a b hab
    have he := congr_digits ((m : PadicInt p) * (a.val : PadicInt p)) ((m : PadicInt p) * (b.val : PadicInt p)) n
      (fun i hi => congrFun hab ⟨i, hi⟩)
    simp only [map_mul, map_natCast, ZMod.natCast_zmod_val] at he
    exact ((ZMod.isUnit_iff_coprime m _).mpr (hm.pow_right n)).mul_left_cancel he
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simp [ZMod.card]⟩
  obtain ⟨a, rfl⟩ := hb.surjective w
  refine ⟨a, ?_⟩
  ext x
  have hf : (fun i : Fin n => digit p (m * x) i.val) = f (PadicInt.toZModPow n x) := by
    funext i
    exact digit_congr (n := n) (by simp) i i.isLt
  simp only [Set.mem_ofPred_eq, hf, hinj.eq_iff]

theorem prefix_measurable (hm : Nat.Coprime m p) (n : ℕ) :
    Measurable (fun (x : PadicInt p) (i : Fin n) => digit p (m * x) i.val) := by
  apply measurable_to_countable
  intro x
  let w := fun i : Fin n => digit p (m * x) i.val
  change MeasurableSet {z : PadicInt p | (fun i : Fin n => digit p (m * z) i.val) = w}
  obtain ⟨a, ha⟩ := prefix_fiber hm n w
  rw [ha, residue_closedBall]
  exact Metric.isClosed_closedBall.measurableSet

theorem prefix_law (hm : Nat.Coprime m p) (n : ℕ) :
    μ.map (fun x (i : Fin n) => digit p (m * x) i.val) =
      Measure.pi (fun _ : Fin n => (uniformOn Set.univ : Measure (Fin p))) := by
  rw [← uniformOn_pi, show (Set.univ.pi fun _ : Fin n => (Set.univ : Set (Fin p))) = Set.univ by simp]
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (prefix_measurable hm n) (measurableSet_singleton _)]
  change μ {x | (fun i : Fin n => digit p (m * x) i.val) = w} = _
  obtain ⟨a, ha⟩ := prefix_fiber hm n w
  rw [ha, residue_mass, inv_pow, ← Nat.cast_pow, ENNReal.ofReal_inv_of_pos
    (by exact_mod_cast pow_pos hp.out.pos n), ENNReal.ofReal_natCast, uniformOn_univ]
  simp

end

end SignedPowerCriterionEquidistributionPositiveEntropy
