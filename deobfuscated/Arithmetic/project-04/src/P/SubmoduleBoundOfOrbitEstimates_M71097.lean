import P.IterateGrowthBounds_M33989
import P.AlgebraicRelationOfCofiniteSpecializat_M30747
set_option autoImplicit false

namespace UniformPoints_1.ValuedSubmodules.W
open UniformBounds_1 UniformPoints_1.W Submodule
theorem submodule_bound_of_orbit_estimates (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_unique_power_series_lift : UniformBounds_1.intermediate_field_ideal_condition_2) (exists_uniform_section_bound : UniformBounds_1.intermediate_ideal_condition_1) (even_theta_relation_estimate : UniformBounds_1.ExtendedRiemannHypothesis_1) (ord : UniformBounds_1.even_theta_compatibility) (field_tower_derivation_property_of_uniformity : UniformBounds_1.power_series_subspace_bound_transfer) (exists_algebraic_theta_stabilizer : UniformBounds_1.bounded_signed_level_realization) (cn : UniformBounds_1.intermediate_field_ideal_condition) (sub : UniformBounds_1.parabolic_automorphism_condition) (scaled_ratio_mem_valuation_subring : UniformBounds_1.number_field_analytic_bound_criterion) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition)
    (tow : UniformBounds_1.valuation_intermediate_condition) : UniformPoints_1.W.residue_valuation_condition := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * AlgebraicSubextensions.mem_level_three_of_related n))) := ⟨_, fun _ => rfl⟩
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), fun n m => ?_, ?_⟩
  · have k : has_normalized_inverse_data 7 10 (n + m) (n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n) :=
      .mul (.mul (.factorial_mem_prime_of_log_norm_bound .measure_singleton_eq_zero) (.mul .exists_exponential_counting_parameters (.pow .exists_exponential_counting_parameters .measure_singleton_eq_zero))) (.pow (.resolution_step_of_smooth (.mul (.mul .exists_exponential_counting_parameters (.pow .exists_exponential_counting_parameters .measure_singleton_eq_zero)) .exists_exponential_counting_parameters)) .measure_singleton_eq_zero)
    have b : has_normalized_inverse_data 7 20 (n + m) (a n) := by
      rw [ha, AlgebraicSubextensions.mem_level_three_of_related]
      exact .add .exists_exponential_counting_parameters (.mul .exists_exponential_counting_parameters (.mul (.pow .exists_exponential_counting_parameters .measure_singleton_eq_zero) (.mul (.mul .exists_exponential_counting_parameters .measure_singleton_eq_zero) (.mul .exists_exponential_counting_parameters k.mono))))
    exact has_normalized_inverse_data.mono (j := 30) (.pow (.add (.resolution_step_of_smooth (.mul .exists_exponential_counting_parameters b.mono)) (.add (.resolution_step_of_smooth (.mul (.mul (.resolution_step_of_smooth (.mul .exists_exponential_counting_parameters b.mono)) .measure_singleton_eq_zero) .measure_singleton_eq_zero)) b.mono)) (.resolution_step_of_smooth .measure_singleton_eq_zero))
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ quadratic_form_eq_neg_trace g gt cd μ mu_ne_zero w b exi_122 l r
  obtain ⟨i, i0, ne, -⟩ := (uniform_algebra_bounds_of_dehomogenization k K fg σ z D f 0).2.2.2.2.2 gt
  exact parabolic_induction_step sub scaled_ratio_mem_valuation_subring uniform_algebra_bounds_of_dehomogenization tow (uniform_arithmetic_bounds exists_homogeneous_of_bounded_polynomial exists_unique_power_series_lift exists_uniform_section_bound even_theta_relation_estimate ord field_tower_derivation_property_of_uniformity exists_algebraic_theta_stabilizer cn n) (ha n) m0 h (n + 1) k k K σ z D quadratic_form_eq_neg_trace f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ mu_ne_zero ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ mu_ne_zero, (scaled_ratio_mem_valuation_subring k k K _ i).1 ne⟩
    ⟨w, b, exi_122, l, by rwa [exi_111, span_eq]⟩
end UniformPoints_1.ValuedSubmodules.W
