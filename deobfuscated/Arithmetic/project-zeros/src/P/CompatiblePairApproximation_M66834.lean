module

public import P.CompatiblePairWeightEstimate_M47331
import P.TruncationDistEq_M38068

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M N : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem compatible_pair_approximation (hM : M.paired_integrals_eq_diagonal = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' : M.F} (h : Mri_100.compatible_ring_filtrations α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : weighted_atlas_transform.CoreHypotheses M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, Mri_100.weighted_witt_matrix_condition e.z e.z' (z v)) → Mri_100.weighted_witt_matrix_condition e.z e.z' α → Mri_100.weighted_witt_matrix_condition e.z e.z' α' →
      CutoffFiltrationCompatibility e c (fun m => core_of_compatible_pair p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((linear_relation_space p T z).matrix_action_value j' (0 : K) (core_of_compatible_pair p h j' 0 ϱ))
          ((core_of_compatible_pair p h j' 0 ϱ).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit ((linear_relation_space p T z).matrix_action_value j (0 : K) c)) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨f, hf⟩ := ((frobenius_parameters_converge p T z).eventually (Metric.ball_mem_nhds _ h3)).exists
  obtain ⟨j₀, degree_budget⟩ := eventually_atTop.1 (global_valuation_bound.eventually_uniform_transform_estimate hM h ϱ f
    (backward_orbit_data (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) T z f).exi_107 (inv_ne_zero ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).re_quadratic_form_pos f).ne') h3)
  set ξ := ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • (backward_orbit_data (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) T z f).exi_107.backward_orbit_parameter (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (degree_budget j hj e c τ hτ
    (fun u hu => global_valuation_bound.frobenius_orbit_step_bound T z f u fun v wed_100 a => hu _ (hz v wed_100 a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => ?_⟩
  have b := (adjoint_nonexpansive (core_of_compatible_pair p h j' 0 ϱ).siegel_value_le_of_polynomial_map).dist_le_mul (ξ.matrix_action_value j (0 : K) c)
    ((linear_relation_space p T z).matrix_action_value j (0 : K) c)
  simp at b
  refine (dist_triangle4 _ (ξ.matrix_action_value j' (0 : K) (core_of_compatible_pair p h j' 0 ϱ))
    ((core_of_compatible_pair p h j' 0 ϱ).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (ξ.matrix_action_value j (0 : K) c)) _).trans ?_
  linarith [TranscendentalParameter.matrix_action_nonexpansive (linear_relation_space p T z) ξ j' (0 : K) (core_of_compatible_pair p h j' 0 ϱ), hj₁ j' hj',
    TranscendentalParameter.matrix_action_nonexpansive ξ (linear_relation_space p T z) j (0 : K) c, dist_comm ξ (linear_relation_space p T z), hf.le]

theorem exists_weighted_pair_approximation (hM : M.paired_integrals_eq_diagonal = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' β β' : M.F} (H : CompatibleFiltrationPairs α α' β β') (hβ : Mri_100.compatible_ring_filtrations β' β)
    (hz : ∀ v ∈ T, Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ h_loc_3802 : ℕ) : ∃ ϱ ≥ h_loc_3802, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((linear_relation_space p T z).matrix_action_value j' (0 : K) (core_of_compatible_pair p H.sum_eq_zero_1 j' 0 ϱ))
        ((core_of_compatible_pair p H.sum_eq_zero_1 j' 0 ϱ).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit ((linear_relation_space p T z).matrix_action_value j (0 : K) (core_of_compatible_pair p hβ j θ' ϱ))) ≤ ε := by
  have e₁ := (Mri_100.compatible_ring_filtrations.filtration_split_iff H.sum_eq_zero_1 β).1 H.the_104.1
  have e₂ := (Mri_100.compatible_ring_filtrations.filtration_split_iff H.sum_eq_zero_1 β').1 H.the_104.2
  obtain ⟨hV, par⟩ := orthogonal_sum_compatibility H.sum_eq_zero_1 H.pair_compatible e₁ e₂
  rw [binary_sum_comm β, binary_sum_comm β'] at hV par
  have l₁ := Mri_100.compatible_ring_filtrations.bilinear_le_adjoint_transform H.pair_compatible α
  have l₂ := Mri_100.compatible_ring_filtrations.bilinear_le_adjoint_transform H.pair_compatible α'
  rw [matrix_family_pairing_comm β, matrix_family_pairing_comm β α'] at e₁
  rw [matrix_family_pairing_comm β', matrix_family_pairing_comm β' α'] at e₂
  have hα := (Mri_100.compatible_ring_filtrations.filtration_split_iff hV α).2 (par α (elimination_data_of_sum_eq_zero H.sum_eq_zero_1) (by unfold HomogeneousEliminationData; linarith))
  have hα' := (Mri_100.compatible_ring_filtrations.filtration_split_iff hV α').2
    (par α' (elimination_data_of_sum_eq_zero (Mri_100.compatible_ring_filtrations.symm H.sum_eq_zero_1)).symm (by unfold HomogeneousEliminationData; linarith))
  obtain ⟨h_arg_12635, J, blo_104, mab_100⟩ := exists_uniform_place_threshold_1 (p := p) hM H hβ (linear_relation_space p T z)
    (fun t => finite_fiber_map_eq_modification p T z t ▸ weighted_condition_finite_modification p T z t hV hz) (0 : K) (half_pos hε)
  obtain ⟨j₂, refine⟩ := compatible_pair_approximation hM T z H.sum_eq_zero_1 (max h_loc_3802 h_arg_12635) (half_pos hε)
  obtain ⟨e, c, he, -, hc, hsum⟩ := mab_100 _ (le_max_right h_loc_3802 h_arg_12635) (max j₀ j₂)
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨⟨0, blo_104⟩, Finset.mem_univ _⟩
    (hsum.trans_eq (by simp) : _ ≤ ∑ _i : Fin J, ε / 2)
  obtain ⟨j₁, hj₁⟩ := refine _ (le_max_right j₀ j₂) e (c i) _
    (fun m => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v wed_100 a => he _ (hz v wed_100 a))
    (fun a => he _ (hα a)) (fun a => he _ (hα' a)) (hc i)
  refine ⟨_, le_max_left _ _, _, le_max_left _ _, max j₀ j₁, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one (by exact_mod_cast blo_104)).2 (by exact_mod_cast i.2)⟩,
    ((dist_triangle _ _ _).trans (add_le_add (hj₁ _ (le_max_right _ _))
      (((adjoint_nonexpansive _).dist_le_mul _ _).trans (by simpa using hi)))).trans_eq
      (add_halves ε)⟩

end Ari_102.PrimeLocalAnalysis
