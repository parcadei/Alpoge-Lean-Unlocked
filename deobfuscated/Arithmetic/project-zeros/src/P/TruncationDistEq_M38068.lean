module

public import P.ExistsFractionalRepresentatives_M12266
public import P.ResidueWeightEqSucc_M71103

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.global_valuation_bound
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem truncation_dist_eq {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] {x : Mri_100 L} {y : Mri_100 L'}
    (h : x.exists_computable_theta_level = y.exists_computable_theta_level) (A : ℝ≥0) :
    dist x (x.prime_weight_bound_of_uniform_estimate A) = dist y (y.prime_weight_bound_of_uniform_estimate A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Mri_100.dist_truncate_sq, Mri_100.dist_truncate_sq, h]

theorem projective_step_transform_le (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ)
    (u : M.toint_102.admissible_endomorphisms) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).transform_submodule u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((projective_filtration_data T z R).exi_107.step a).b q).transform_submodule u ≤ ((projective_filtration_data T z R).exi_107.step a).b q := by
  refine (exists_invariant_product_filtration _ u fun v b => ?_).2.1 _ q
  simp only [projective_filtration_data, filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
  split_ifs
  exacts [le_top, hu _ (T.equivFin.symm v).2 _, (int_102.Sub.transform_submodule_galois_connection u).l_bot.le]

theorem frobenius_orbit_step_bound (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ)
    (u : M.toint_102.admissible_endomorphisms) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).transform_submodule u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((backward_orbit_data (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) T z f).exi_107.step a).b q).transform_submodule u ≤
      ((backward_orbit_data (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) T z f).exi_107.step a).b q := by
  classical
  refine projective_step_transform_le _ _ _ u (fun v wed_100 b => ?_) a q
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 wed_100
  rw [Mri_100.smul_step_bounds (ThresholdIndexedPath.re_quadratic_form_pos _ f).ne', ThresholdIndexedPath.up_specialization]
  exact hu s hs _

theorem eventually_uniform_transform_estimate (hM : M.paired_integrals_eq_diagonal = 1) {α α' : M.F} (h : Mri_100.compatible_ring_filtrations α α') (ϱ f : ℕ) (b : FixedPairDecomposition M)
    {t : ℝ≥0} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (e c : weighted_atlas_transform.CoreHypotheses M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toint_102.admissible_endomorphisms, (∀ S, Mri_100.filtration_pair_compatible_1 e.z e.z' S → S.transform_submodule u ≤ S) →
        ∀ a q, ((b.step a).b q).transform_submodule u ≤ (b.step a).b q) →
      Mri_100.weighted_witt_matrix_condition e.z e.z' α → Mri_100.weighted_witt_matrix_condition e.z e.z' α' →
      CutoffFiltrationCompatibility e c (fun m => core_of_compatible_pair p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (TranscendentalParameter.matrix_action_value (t • b.backward_orbit_parameter (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f) j' (0 : K) (core_of_compatible_pair p h j' 0 ϱ))
          ((core_of_compatible_pair p h j' 0 ϱ).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit
            (TranscendentalParameter.matrix_action_value (t • b.backward_orbit_parameter (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f) j (0 : K) c)) ≤ ε := by
  set ξ := t • b.backward_orbit_parameter (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f
  obtain ⟨A, hA⟩ := ((Mri_100.tendsto_filtration_approx ξ).eventually
    (Metric.closedBall_mem_nhds ξ (show 0 < ε / 4 by positivity))).exists
  have hη : 0 < (ε / (4 * (A + 1))) ^ 2 := by positivity
  have := b.fin.to_subtype
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step =>
    exists_compatible_endomorphism h ϱ f (X := B) (by obtain ⟨_, a, rfl⟩ := B; exact b.deg a) hη]
    with j hj e c τ hτ hu h₁ h₂ hc
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step => hj B e c τ hτ
    (fun u hu' q => by obtain ⟨_, a, rfl⟩ := B; exact hu u hu' a q) h₁ h₂ hc] with j' hj'
  refine (dist_le_truncation_errors_add hM (η := (ε / (4 * (A + 1))) ^ 2) (fun s => ?_) A).trans ?_
  · rw [TranscendentalParameter.matrix_action_value_smul, TranscendentalParameter.matrix_action_value_smul, Fin_101.MeasurePreservingSubmoduleMap.action_smul, Mri_100.smul_step_bounds ht, Mri_100.smul_step_bounds ht]
    exact hj' ⟨_, s / t, rfl⟩
  rw [truncation_dist_eq (TranscendentalParameter.theta_level_matrix_action _ _ _ _) A, truncation_dist_eq ((Fin_101.MeasurePreservingSubmoduleMap.adjoint_preserves_theta_level _ _).trans
    (TranscendentalParameter.theta_level_matrix_action _ _ _ _)) A, Real.sqrt_sq (by positivity), dist_comm]
  have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [A.2]
  linarith [Metric.mem_closedBall.1 hA]

end Ari_102.PrimeLocalAnalysis.global_valuation_bound
