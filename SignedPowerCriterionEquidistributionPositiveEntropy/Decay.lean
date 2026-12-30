/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.OrbitIntegral
public import SignedPowerCriterionEquidistributionPositiveEntropy.Selection
public import SignedPowerCriterionEquidistributionPositiveEntropy.Weyl
public import SignedPowerCriterionEquidistributionPositiveEntropy.Converse

/-!
# Frequency decay along the multiplier set

Select rows inside a putative infinite failure set. Comparing their
integrals with independent conditional draws contradicts the simultaneous
resampling bound. The cutoff is chosen after the rows.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

variable {p : ℕ} [hp : Fact p.Prime] {M : Set ℕ}

private theorem character_scale (p r : ℕ) [hprime : Fact p.Prime] (h : ℤ)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ z z' : UnitAddCircle, dist z z' ≤ ((r : ℝ)+2)/(p : ℝ)^q →
      dist (fourier h z) (fourier h z') ≤ δ := by
  obtain ⟨ε,hε,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (fourier h : C(UnitAddCircle, ℂ)).continuous) δ hd
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hprime.out.one_lt
  have ht : Tendsto (fun q : ℕ => ((r : ℝ)+2) / (p : ℝ)^q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp')
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with q hq
  exact fun _ _ hz => (hf (hz.trans_lt hq)).le

private theorem too_large {K R N : ℕ} (hk : 0 < K) (hr : 0 < R) (hn : N = R+R)
    {δ : ℝ} (hd : 0 < δ) (f : Fin K → ℕ → ℂ)
    (hu : (∑ i, ∑ v ∈ range R, ‖f i v‖) ≤ δ * (N * (K : ℝ)))
    (hl : ∀ i, ∀ v ∈ range R, 4 * δ ≤ ‖f i v‖) : False := by
  have h := (sum_le_sum fun i _ => sum_le_sum (hl i)).trans hu
  simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_fin,hn,Nat.cast_add] at h
  have hpos : 0 < δ * (R : ℝ) * K := by positivity
  linarith

private theorem norm_gap {a b c : ℂ} {δ : ℝ}
    (h : 8 * δ ≤ ‖a‖) (h' : dist a b ≤ δ) (h'' : ‖c‖ ≤ 3 * δ) :
    4 * δ ≤ ‖b - c‖ := by
  rw [dist_eq_norm] at h'
  linarith [norm_le_norm_sub_add a b, norm_le_norm_sub_add b c]

theorem finite_large_coefficients
    (hA : ∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite)
    (hu : ∀ m ∈ M, Nat.Coprime m p) (μ : ProbabilityMeasure UnitAddCircle)
    (hm : Ergodic (timesMap p) μ.toMeasure) (he : 0 < entropyBase p (timesMap p) μ)
    (h : ℤ) (hh : h ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    {m ∈ M | 8 * δ ≤ ‖∫ z, fourier (h * m) z ∂μ.toMeasure‖}.Finite := by
  by_contra hbad
  let B := {m ∈ M | 8 * δ ≤ ‖∫ z, fourier (h * m) z ∂μ.toMeasure‖}
  obtain ⟨L,r,hL,hdraw⟩ := orbit_draw hm he h hh hd
  obtain ⟨q₀,hLq,hq⟩ := ((eventually_ge_atTop L).and (character_scale p (r+1) h hd)).exists
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hLq
  let q := k+L
  have hq' : 0 < q := by unfold q; omega
  obtain ⟨K,hK,hb⟩ := (product_bound p (Nat.succ_pos r) hq' hd).exists
  obtain ⟨S,a,v,e,hS,ha,hrow,hsep⟩ := selection hA hu (show B ⊆ M from fun _ h => h.1)
    hbad r q K
  let f := S.equivFinOfCardEq hS
  let m := fun i => (f.symm i).val
  have hi : Function.Injective m := Subtype.val_injective.comp f.symm.injective
  have hmem : ∀ i, m i ∈ S := fun i => (f.symm i).property
  have ht := fun i => hrow _ (hmem i)
  let u (i : Fin K) : Fin (r+1) → PadicInt p := Fin.cons (v (m i)) a
  have hun (i : Fin K) (b : Fin (r+1)) : IsUnit (u i b) := by
    cases b using Fin.cases with
    | zero => exact (ht i).1.2.1
    | succ j => exact ha j
  have hc (i i' : Fin K) (b : Fin (r+1)) (hb : 0 < b.val) : u i b = u i' b := by
    cases b using Fin.cases with
    | zero => simp at hb
    | succ j => rfl
  let E := univ.sup fun i => max (m i) (univ.sup (e (m i)))
  have hE (i : Fin K) : max (m i) (univ.sup (e (m i))) ≤ E :=
    le_sup (f := fun i => max (m i) (univ.sup (e (m i)))) (mem_univ i)
  have he' (i b) : e (m i) b ≤ E :=
    (le_sup (f := e (m i)) (mem_univ b)).trans ((le_max_right _ _).trans (hE i))
  let R := E+q
  let N := R+R
  have hN : E+R+q ≤ N := by unfold N R; omega
  let w (i) := μ.toMeasure.real (cylinderIndex p N ⁻¹' {i})
  let x (i : Fin (p^N)) := (i.val : PadicInt p)
  let φ := fun (_ : Fin K) (_ : Fin (r+1)) (z : ZMod (p^q)) => fourier h (ZMod.toAddCircle z)
  have hs : ∑ i, w i = 1 := fiber_sum _ (cylinder_fiber N)
  have hp0 := hp.out.pos
  have hub := hb w (fun _ => measureReal_nonneg) hs x (e ∘ m) (fun i => (ht i).2)
    (fun i i' hii => hsep _ (hmem i) _ (hmem i') (hi.ne hii)) E R N hN he' u hc φ
    (fun _ _ _ => (Circle.norm_coe _).le)
  refine too_large hK (show 0 < R by unfold R; omega) rfl hd _ hub ?_
  intro i j hj
  have hj' := mem_range.mp hj
  let A := fun b => E - e (m i) b + j
  have hdraw' := hdraw N k A (fun b => by unfold A; unfold q at hN; omega) (u i) (hun i)
  have hm' : m i ≤ p^(E+j) := by
    have hle : m i ≤ E+j := ((le_max_left _ _).trans (hE i)).trans (Nat.le_add_right _ _)
    exact hle.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hp.out.two_le _))
  have hint := orbit_integral hm.toMeasurePreserving h hm' (show E+j+q ≤ N by omega)
    (e (m i)) (fun b => (he' i b).trans (Nat.le_add_right _ _)) (u i)
    ((ht i).1.2.2.1.symm.trans (sum_congr rfl (fun _ _ => mul_comm _ _))) hq
  have heq (b) : E+j-e (m i) b = E-e (m i) b+j := by have := he' i b; omega
  simp only [heq] at hint
  have hlow := (ht i).1.1.2
  exact norm_gap hlow hint hdraw'

theorem circle_criterion (hu : ∀ m ∈ M, Nat.Coprime m p) :
    (∀ D R : ℕ, 0 < D → 1 ≤ R →
      {m ∈ M | signedPowerWeight p (↑(D * m) : ℤ) ≤ R}.Finite) ↔
    (∀ μ : ProbabilityMeasure UnitAddCircle, Ergodic (timesMap p) μ.toMeasure →
      0 < entropyBase p (timesMap p) μ →
      Tendsto (fun m => timesPushforward m μ) (atTop ⊓ principal M) (𝓝 circleLebesgue)) := by
  refine ⟨?_,convergence_implies_escape⟩
  intro hA μ hm he
  apply weak_of_frequency_decay
  intro h hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := finite_large_coefficients hA hu μ hm he h hh (show 0 < ε/8 by positivity)
  obtain ⟨n,hn⟩ := ht.bddAbove
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_gt_atTop n] with m hm' hmem
  rw [dist_zero_right]
  by_contra! hle
  exact hm'.not_ge (hn (show m ∈ _ from ⟨hmem,by linarith⟩))

end SignedPowerCriterionEquidistributionPositiveEntropy
