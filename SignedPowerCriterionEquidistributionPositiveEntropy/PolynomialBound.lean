/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.GoodRows

/-!
# Resampling trigonometric polynomials

Apply the product estimate to the finite collection of frequencies of a
fixed test. A translation may depend on the row and output position,
since it only multiplies a character by a phase.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset Submodule

theorem polynomial_bound (p : ℕ) [Fact p.Prime] {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    (g : C(UnitAddCircle, ℂ)) (hg : g ∈ span ℂ (Set.range (@fourier (1 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧
    ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] (w : Ω → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    ∀ (x : Ω → PadicInt p) (e : Fin K → Fin r → ℕ),
    (∀ i a b, a < b → e i b + q ≤ e i a) →
    (∀ i i', i ≠ i' → ∀ a b c d, a < b → c < d →
      e i a - e i b ≠ e i' c - e i' d) →
    ∀ E M N : ℕ, E+M+q ≤ N → (∀ i b, e i b ≤ E) →
    ∀ a : Fin K → Fin r → PadicInt p,
    (∀ i i' (b : Fin r), 0 < b.val → a i b = a i' b) →
    ∀ c : Fin K → ℕ → UnitAddCircle,
    ‖(∑ i, ∑ v ∈ range M, ∑ t, (w t : ℂ) * g (c i v +
        ∑ b, ZMod.toAddCircle (window (E - e i b + v) q (a i b * x t)))) -
      ∑ i, ∑ v ∈ range M, ∑ t, (w t : ℂ) *
        draw w x (fun b => E - e i b + v) q (a i) (c i v) t g‖
      ≤ ε * (N * (K : ℝ)) := by
  obtain ⟨S,η,hη,ht⟩ := finite_test g hg hε
  filter_upwards [product_bound p hr hq hη] with K hK
  refine ⟨hK.1, ?_⟩
  intro Ω _ _ w hw hs x e hgap hd E M N hN he a ha c
  let y := fun i v t => c i v + ∑ b, ZMod.toAddCircle (window (E - e i b + v) q (a i b * x t))
  let T : C(UnitAddCircle, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => (∑ i, ∑ v ∈ range M, ∑ t, (w t : ℂ) * f (y i v t)) -
      ∑ i, ∑ v ∈ range M, ∑ t, (w t : ℂ) *
        draw w x (fun b => E - e i b + v) q (a i) (c i v) t f
    map_add' := by
      intro f g
      simp only [draw_add, ContinuousMap.add_apply, mul_add, sum_add_distrib]
      ring
    map_smul' := by
      intro b f
      simp only [draw_smul, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_sub, mul_sum, mul_left_comm b] }
  apply ht _ (by positivity) T
  intro h _
  let φ := fun (_ : Fin K) (_ : Fin r) (u : ZMod (p^q)) => fourier h (ZMod.toAddCircle u)
  have hb := hK.2 w hw hs x e hgap hd E M N hN he a ha φ
    (fun _ _ _ => (Circle.norm_coe _).le)
  refine le_trans ?_ hb
  simp only [T, LinearMap.coe_mk, AddHom.coe_mk, y]
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro v _
  simp_rw [fourier_translate_sum, draw_fourier, mul_left_comm (↑(w _) : ℂ) (fourier h (c i v)),
    ← mul_sum, ← mul_sub, norm_mul]
  rw [show ‖fourier h (c i v)‖ = 1 from Circle.norm_coe _, one_mul]

end SignedPowerCriterionEquidistributionPositiveEntropy
