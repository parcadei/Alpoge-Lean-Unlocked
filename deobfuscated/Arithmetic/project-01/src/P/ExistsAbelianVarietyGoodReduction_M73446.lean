import P.ExistsUniformLevelForMultiples_M82442
import P.ExistsLevelForAllMultiples_M14428
import P.DedekindExtensionConditionHolds_M58321
import P.ExistsSiegelPeriodData_M15670

namespace w_arith.AbelianHeights_1

theorem lang_silverman_and_differential_of_bound (hD : theta_ratio_derivative_polynomial)
    (hT : period_function_algebra_trdeg_bound) (hG : period_coordinate_rank_of_nonvanishing) (blo_104 : period_locus_analytic_of_rank)
    (hK : period_locus_local_of_analytic) (hO : analytic_field_condition_of_local_period_loci)
    (h_arg_7791 : dedekind_prime_condition_31) (h_arg_4676 : ideal_norm_condition_12) :
    lang_silverman_constant_discr_bound ∧ number_field_differential_condition_1 :=
  ⟨lang_silverman, number_field_differential_of_dedekind hD hT hG blo_104 hK hO h_arg_7791 h_arg_4676⟩

theorem polynomial_and_differential_of_bound (hD : theta_ratio_derivative_polynomial)
    (hT : period_function_algebra_trdeg_bound) (hG : period_coordinate_rank_of_nonvanishing) (blo_104 : period_locus_analytic_of_rank)
    (hK : period_locus_local_of_analytic) (hO : analytic_field_condition_of_local_period_loci)
    (h_arg_7791 : dedekind_prime_condition_31) (h_arg_4676 : ideal_norm_condition_12) :
    number_field_polynomial_condition_130 ∧ number_field_differential_condition_1 :=
  ⟨number_field_polynomial_condition_holds_8, number_field_differential_of_dedekind hD hT hG blo_104 hK hO h_arg_7791 h_arg_4676⟩

theorem dedekind_conditions_of_bound (hD : theta_ratio_derivative_polynomial)
    (hT : period_function_algebra_trdeg_bound) (hG : period_coordinate_rank_of_nonvanishing) (blo_104 : period_locus_analytic_of_rank)
    (hK : period_locus_local_of_analytic) (hO : analytic_field_condition_of_local_period_loci)
    (h_arg_7791 : dedekind_prime_condition_31) (h_arg_4676 : ideal_norm_condition_12)
    (hS : number_field_ideal_condition_13) : lang_silverman_bound_by_bad_primes ∧ dedekind_extension_condition_9 ∧ dedekind_ring_condition_3 :=
  ⟨dedekind_field_condition_holds_12, dedekind_extension_of_arithmetic hD hT hG blo_104 hK hO h_arg_7791 h_arg_4676 hS,
    dedekind_ring_of_arithmetic hD hT hG blo_104 hK hO h_arg_7791 h_arg_4676 hS⟩


theorem lang_silverman_and_differential : lang_silverman_constant_discr_bound ∧ number_field_differential_condition_1 :=
  ⟨lang_silverman, number_field_differential_condition_holds⟩

theorem polynomial_and_differential_conditions : number_field_polynomial_condition_130 ∧ number_field_differential_condition_1 :=
  ⟨number_field_polynomial_condition_holds_8, number_field_differential_condition_holds⟩

theorem dedekind_field_extension_ring_conditions :
    lang_silverman_bound_by_bad_primes ∧ dedekind_extension_condition_9 ∧ dedekind_ring_condition_3 :=
  ⟨dedekind_field_condition_holds_12, dedekind_extension_condition_holds_12, dedekind_ring_condition_holds⟩


open Module NumberField IsDedekindDomain in
theorem exists_abelian_variety_good_reduction (g : ℕ) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety_1 K)
      (S : Finset (HeightOneSpectrum (𝓞 K))),
      A.dim = g ∧ A.admits_siegel_period_matrix ∧ ∀ w ∉ S, A.local_reduction_condition_2 w := by
  obtain ⟨K, hK, A, σ, Ω, S, hd, h_mem_2487, hT, hS⟩ := NumberFieldEmbeddings_1.exists_siegel_period_data g
  exact ⟨K, hK, A, S, hd, ⟨σ, Ω, h_mem_2487, hT⟩, hS⟩

end w_arith.AbelianHeights_1
