/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.PolynomialBound

/-!
# Bookkeeping for the finite entropy inequality

Combine the real parts of the two sums in the resampling estimate. The
uniform law on distinct prefixes has entropy equal to the logarithm of
the size of its support.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Finset

theorem uniform_label {α : Type} (p : ℝ) {l : ℕ} (hl : 0 < l)
    (x : Fin l → α) (hx : Function.Injective x) :
    labelEntropy p (fun _ => (l : ℝ)⁻¹) x = Real.logb p l := by
  have hl' : (l : ℝ) ≠ 0 := by positivity
  have h (i : Fin l) : labelMass (fun _ => (l : ℝ)⁻¹) x (x i) = (l : ℝ)⁻¹ := by
    simp [labelMass, hx.eq_iff]
  simp [labelEntropy, h, Real.logb_inv, hl']

theorem cost_sum {K l M : ℕ} (hl : 0 < l) (f : Fin K → ℕ → Fin l → ℂ)
    (P : Fin K → Fin l → ℝ) (N D : ℝ)
    (h : ∀ i t, ∑ v ∈ range M, (f i v t).re ≤ N * P i t + D) :
    (∑ i, ∑ v ∈ range M, ∑ t, ((↑((l : ℝ)⁻¹) : ℂ) * f i v t)).re ≤
      (l : ℝ)⁻¹ * N * (∑ i, ∑ t, P i t) + K * D := by
  have hl' : (l : ℝ) ≠ 0 := by positivity
  rw [Complex.re_sum, mul_sum, show (K : ℝ)*D = ∑ _ : Fin K, D by simp,
    ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← mul_sum]
  have hb := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun t _ => h i t))
    (by positivity : 0 ≤ (l : ℝ)⁻¹)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hl', one_mul] at hb
  exact hb

theorem loss_bound {c U H ε δ N M K l R : ℝ}
    (hc : 0 ≤ c) (hU : c ≤ U) (hu : U ≤ 1) (hε : 0 ≤ ε) (hδ : 10*ε ≤ δ)
    (hn : 0 < N) (hm : 0 ≤ M) (hm' : M ≤ N) (hk : 0 ≤ K) (hl : 0 < l)
    (he : N-M ≤ ε*N) {a b : ℂ}
    (ha : a.re ≤ l⁻¹*N*R + K*(M*(2*ε)))
    (hb : K*(M*(c-3*ε) + (U-3*ε-(c-3*ε))*(H-(N-M)-2*M*ε)) ≤ b.re)
    (hab : ‖a-b‖ ≤ ε*(N*K)) :
    (c+(U-c)*(H/N)-δ)*l*K ≤ R := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hab)).1
  rw [Complex.sub_re] at h
  have h1 : (U-c)*(N-M+2*M*ε) ≤ N-M+2*M*ε :=
    mul_le_of_le_one_left (by have := sub_nonneg.mpr hm'; positivity) (by linarith)
  have h2 : c*(N-M) ≤ N-M :=
    mul_le_of_le_one_left (sub_nonneg.mpr hm') (by linarith)
  have h3 : N*c + (U-c)*H - δ*N + M*(2*ε) + ε*N ≤
      M*(c-3*ε) + (U-3*ε-(c-3*ε))*(H-(N-M)-2*M*ε) := by
    linarith [mul_le_mul_of_nonneg_right hm' hε, mul_le_mul_of_nonneg_right hδ hn.le]
  apply (mul_le_mul_iff_right₀ (show 0 < l⁻¹*N by positivity)).mp
  rw [show l⁻¹*N*((c+(U-c)*(H/N)-δ)*l*K) = K*(N*c+(U-c)*H-δ*N) by field_simp]
  linarith [mul_le_mul_of_nonneg_left h3 hk]
end SignedPowerCriterionEquidistributionPositiveEntropy
