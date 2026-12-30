/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SignedPowerCriterionEquidistributionPositiveEntropy.Circle

/-!
# From individual characters to weak convergence

Density of the Fourier span on the circle reduces convergence of the
pushforwards to estimates for individual nonzero integer frequencies.
-/

@[expose] public noncomputable section

namespace SignedPowerCriterionEquidistributionPositiveEntropy

open Filter MeasureTheory
open scoped Classical ENNReal Topology


open Submodule

private theorem test_integrable (μ : ProbabilityMeasure UnitAddCircle)
    (g : C(UnitAddCircle, ℂ)) : Integrable g μ.toMeasure :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem test_distance (μ : ProbabilityMeasure UnitAddCircle)
    (f g : C(UnitAddCircle, ℂ)) :
    dist (∫ x, f x ∂μ.toMeasure) (∫ x, g x ∂μ.toMeasure) ≤ dist f g := by
  rw [dist_eq_norm, ← integral_sub (test_integrable μ f) (test_integrable μ g)]
  have h (x : UnitAddCircle) : ‖f x - g x‖ ≤ dist f g := by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist x
  simpa using norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (f := fun x => f x - g x)
    (Eventually.of_forall h)

theorem approximate_character_span (f : C(UnitAddCircle, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ span ℂ (Set.range (@fourier (1 : ℝ))), dist f g < ε := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h : f ∈ (span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    exact mem_top
  exact Metric.mem_closure_iff.mp h ε hε

theorem weak_of_characters {ι : Type*} {l : Filter ι}
    (ν : ι → ProbabilityMeasure UnitAddCircle)
    (h : ∀ k : ℤ, k ≠ 0 → Tendsto (fun i => ∫ x, fourier k x ∂(ν i).toMeasure) l (𝓝 0)) :
    Tendsto ν l (𝓝 circleLebesgue) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hspan (g : C(UnitAddCircle, ℂ)) (hg : g ∈ span ℂ (Set.range (@fourier (1 : ℝ)))) :
      Tendsto (fun i => ∫ x, g x ∂(ν i).toMeasure) l
        (𝓝 (∫ x, g x ∂circleLebesgue.toMeasure)) := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k,rfl⟩ := hg
      by_cases hk : k = 0
      · simp [hk, tendsto_const_nhds]
      have hz : (∫ x, fourier k x ∂circleLebesgue.toMeasure) = 0 :=
        integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
          (fourier_add_half_inv_index hk zero_lt_one)
      rw [hz]
      exact h k hk
    | zero => simp [tendsto_const_nhds]
    | add a b _ _ ha hb =>
      simp only [ContinuousMap.add_apply, integral_add (test_integrable _ a) (test_integrable _ b)]
      exact ha.add hb
    | smul c f _ hf =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
      exact hf.const_mul c
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro F
  let f := F.toContinuousMap
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,hd⟩ := approximate_character_span f (show 0 < ε/3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hspan g hg) (ε/3) (by positivity)] with i hi
  have h₁ := (test_distance (ν i) f g).trans_lt hd
  have h₂ := (test_distance circleLebesgue g f).trans_lt ((dist_comm g f).trans_lt hd)
  exact (dist_triangle4 _ _ _ _).trans_lt (show _ + _ + _ < ε from
    (add_lt_add (add_lt_add h₁ hi) h₂).trans_eq (by ring))

theorem weak_of_frequency_decay {M : Set ℕ} (μ : ProbabilityMeasure UnitAddCircle)
    (h : ∀ k : ℤ, k ≠ 0 → Tendsto (fun m : ℕ => ∫ x, fourier (k * m) x ∂μ.toMeasure)
      (atTop ⊓ 𝓟 M) (𝓝 0)) :
    Tendsto (fun m => timesPushforward m μ) (atTop ⊓ 𝓟 M) (𝓝 circleLebesgue) := by
  apply weak_of_characters
  intro k hk
  refine (h k hk).congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  unfold timesPushforward
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (show Continuous (timesMap m) from continuous_nsmul m).aemeasurable
    (fourier k).continuous.aestronglyMeasurable]
  simp only [fourier_apply, timesMap, mul_smul, natCast_zsmul]

/-- Correct the constant coefficient to retain the circle integral. -/
theorem approximate_same_mean (f : C(UnitAddCircle, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ span ℂ (Set.range (@fourier (1 : ℝ))),
      (∫ x, g x ∂circleLebesgue.toMeasure) = (∫ x, f x ∂circleLebesgue.toMeasure) ∧
      ∀ x, dist (f x) (g x) < ε := by
  obtain ⟨g,hg,hd⟩ := approximate_character_span f (half_pos hε)
  let c := (∫ x, f x ∂circleLebesgue.toMeasure) - (∫ x, g x ∂circleLebesgue.toMeasure)
  have hc : ‖c‖ ≤ dist f g := by
    rw [show ‖c‖ = _ from (dist_eq_norm _ _).symm]
    exact test_distance circleLebesgue f g
  refine ⟨g + c • fourier 0, add_mem hg (smul_mem _ _ (subset_span ⟨0,rfl⟩)), ?_, ?_⟩
  · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      fourier_zero, mul_one]
    rw [integral_add (test_integrable _ g) (integrable_const _)]
    simp [c]
  intro x
  have h := ContinuousMap.dist_apply_le_dist (f := f) (g := g) x
  apply (dist_triangle _ (g x) _).trans_lt
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    fourier_zero, mul_one, dist_self_add_right]
  linarith

open scoped ComplexConjugate in
/-- Symmetrization gives real values for real input. -/
theorem approximate_real_same_mean (f : C(UnitAddCircle, ℂ)) (hf : ∀ x, conj (f x) = f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ span ℂ (Set.range (@fourier (1 : ℝ))),
      (∫ x, g x ∂circleLebesgue.toMeasure) = (∫ x, f x ∂circleLebesgue.toMeasure) ∧
      (∀ x, conj (g x) = g x) ∧ ∀ x, dist (f x) (g x) < ε := by
  obtain ⟨g,hg,hi,hd⟩ := approximate_same_mean f hε
  have hg' : star g ∈ span ℂ (Set.range (@fourier (1 : ℝ))) := by
    rw [← fourierSubalgebra_coe] at hg ⊢
    exact (@fourierSubalgebra (1 : ℝ)).star_mem' hg
  refine ⟨(2 : ℂ)⁻¹ • (g + star g), smul_mem _ _ (add_mem hg hg'), ?_, ?_, ?_⟩
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.add_apply]
    rw [integral_const_mul, integral_add (test_integrable _ g) (test_integrable _ (star g))]
    change _ * (_ + ∫ x, conj (g x) ∂circleLebesgue.toMeasure) = _
    rw [integral_conj, hi, ← integral_conj]
    simp_rw [hf]
    ring
  · intro x
    change conj ((2 : ℂ)⁻¹ * (g x + conj (g x))) = (2 : ℂ)⁻¹ * (g x + conj (g x))
    simp [add_comm, map_ofNat]
  · intro x
    rw [dist_eq_norm]
    change ‖f x - (2 : ℂ)⁻¹ * (g x + conj (g x))‖ < ε
    rw [show f x - (2 : ℂ)⁻¹ * (g x + conj (g x)) =
        (2 : ℂ)⁻¹ * ((f x - g x) + conj (f x - g x)) by rw [map_sub, hf]; ring,
      norm_mul, norm_inv, Complex.norm_ofNat]
    have h := hd x
    rw [dist_eq_norm] at h
    have hn := norm_add_le (f x - g x) (conj (f x - g x))
    rw [Complex.norm_conj] at hn
    linarith

end SignedPowerCriterionEquidistributionPositiveEntropy
