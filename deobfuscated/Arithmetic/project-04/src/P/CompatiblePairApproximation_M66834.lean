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
variable {K : Type} [Field K] [Infinite K] {M N : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem compatible_pair_approximation (hM : M.paired_integrals_eq_diagonal = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' : M.F}
    (h : Mri_100.compatible_ring_filtrations α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : weighted_atlas_transform.CoreHypotheses M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, Mri_100.weighted_witt_matrix_condition e.z e.z' (z v)) → Mri_100.weighted_witt_matrix_condition e.z e.z' α → Mri_100.weighted_witt_matrix_condition e.z e.z' α' →
      CutoffFiltrationCompatibility e c (fun m => core_of_compatible_pair p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((linear_relation_space p T z).matrix_action_value j' (0 : K) (core_of_compatible_pair p h j' 0 ϱ))
          ((core_of_compatible_pair p h j' 0 ϱ).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit ((linear_relation_space p T z).matrix_action_value j (0 : K) c)) ≤ ε := by
  obtain ⟨f, hf⟩ := ((Metric.tendsto_nhds.1 (frobenius_parameters_converge p T z)) (ε / 3) (by positivity)).exists
  obtain ⟨j₀, degree_budget⟩ := eventually_atTop.1 (global_valuation_bound.eventually_uniform_transform_estimate hM h ϱ f (backward_orbit_data (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) T z f).exi_107
    (inv_ne_zero ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).re_quadratic_form_pos f).ne') (show 0 < ε / 3 by positivity))
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (degree_budget j hj e c τ hτ
    (fun u hu => global_valuation_bound.frobenius_orbit_step_bound T z f u fun v wed_100 a => hu _ (hz v wed_100 a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => (dist_triangle4 _ _ _ _).trans ((add_le_add_three
    ((TranscendentalParameter.matrix_action_nonexpansive ..).trans ((dist_comm ..).trans_le hf.le)) (hj₁ j' hj')
    (((Mri_100.lipschitz_with_one_pullback _ _ _).dist_le_mul _ _).trans ?_)).trans (add_thirds ε).le)⟩
  rw [NNReal.coe_one, one_mul]
  exact (TranscendentalParameter.matrix_action_nonexpansive ..).trans hf.le
theorem exists_weighted_pair_approximation (hM : M.paired_integrals_eq_diagonal = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' β β' : M.F}
    (H : CompatibleFiltrationPairs α α' β β') (hβ : Mri_100.compatible_ring_filtrations β' β) (hz : ∀ v ∈ T, Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ h_loc_3802 : ℕ) : ∃ ϱ ≥ h_loc_3802, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((linear_relation_space p T z).matrix_action_value j' (0 : K) (core_of_compatible_pair p H.sum_eq_zero_1 j' 0 ϱ))
        ((core_of_compatible_pair p H.sum_eq_zero_1 j' 0 ϱ).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit ((linear_relation_space p T z).matrix_action_value j (0 : K) (core_of_compatible_pair p hβ j θ' ϱ))) ≤ ε := by
  obtain ⟨h_loc_18274, h_arg_2537⟩ := exists_common_matrix_levels H.pair_compatible H.sum_eq_zero_1 H.the_104.1 H.the_104.2
  obtain ⟨h_loc_15728, theta_scalar_extension_estimate⟩ := orthogonal_sum_compatibility H.pair_compatible H.sum_eq_zero_1 (H.pair_compatible.weighted_condition_iff_elimination.1 h_loc_18274) (H.pair_compatible.weighted_condition_iff_elimination.1 h_arg_2537)
  have h_loc_15728 : Mri_100.compatible_ring_filtrations (α ⊞₂ β) (α' ⊞₂ β') := h_loc_15728
  have h_loc_20408 {x} (h₁ : Mri_100.weighted_witt_matrix_condition α α' x) (h₂ : Mri_100.weighted_witt_matrix_condition β β' x) : Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') x :=
    h_loc_15728.weighted_condition_iff_elimination.2 (theta_scalar_extension_estimate x (H.pair_compatible.weighted_condition_iff_elimination.1 h₂) (H.sum_eq_zero_1.weighted_condition_iff_elimination.1 h₁))
  have fib (t) : Mri_100.weighted_witt_matrix_condition (α ⊞₂ β) (α' ⊞₂ β') ((linear_relation_space p T z).exi_113 t) := finite_fiber_map_eq_modification p T z t ▸ weighted_condition_finite_modification p T z t h_loc_15728 hz
  obtain ⟨h_arg_12635, J, blo_104, mab_100⟩ := exists_uniform_place_threshold_1 hM H hβ (linear_relation_space p T z) fib (0 : K) (half_pos hε)
  obtain ⟨j₁, refine⟩ := compatible_pair_approximation (p := p) hM T z H.sum_eq_zero_1 (max h_loc_3802 h_arg_12635) (half_pos hε)
  obtain ⟨e, c, the_104, -, exists_iterate_close_to_constant, sum⟩ := mab_100 (max h_loc_3802 h_arg_12635) (le_max_right _ _) (max j₀ j₁)
  have : Nonempty (Fin J) := ⟨⟨0, blo_104⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (g := fun _ => ε / 2) Finset.univ_nonempty
    (sum.trans_eq (by simp))
  obtain ⟨j₂, exists_integral_tuple_of_valuation_bound⟩ := refine (max j₀ j₁) (le_max_right _ _) e (c i) _
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v wed_100 t => the_104 _ (hz v wed_100 t))
    (fun t => the_104 _ (h_loc_20408 H.sum_eq_zero_1.weighted_matrix_condition_self h_loc_18274 t)) (fun t => the_104 _ (h_loc_20408 H.sum_eq_zero_1.weighted_matrix_self h_arg_2537 t)) (exists_iterate_close_to_constant i)
  have pos : (0 : ℝ) < J := Nat.cast_pos.2 blo_104
  refine ⟨max h_loc_3802 h_arg_12635, le_max_left _ _, max j₀ j₁, le_max_left _ _, max j₀ j₂, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one pos).2 (Nat.cast_lt.2 i.2)⟩, ?_⟩
  have cut := (adjoint_nonexpansive (core_of_compatible_pair p H.sum_eq_zero_1 (max j₀ j₂) 0 (max h_loc_3802 h_arg_12635)).siegel_value_le_of_polynomial_map).dist_le_mul_of_le hi
  rw [NNReal.coe_one, one_mul] at cut
  exact (dist_triangle _ _ _).trans ((add_le_add (exists_integral_tuple_of_valuation_bound _ (le_max_right _ _)) cut).trans_eq (add_halves ε))

end Ari_102.PrimeLocalAnalysis
