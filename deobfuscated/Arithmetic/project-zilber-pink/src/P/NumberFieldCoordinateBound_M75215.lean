import P.PadicComplexValuationPartialDeriv_M68534
import P.ExistsScalarsSequenceBound_M50342

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
open Matrix NumberField Module L finitary_prime_condition.MatrixAction B Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100 SiegelGeneratorStep)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational conjugate_orbit_condition subfield_descent_with_bounds intermediate_field_boundedness)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open indexed_polynomial_row.R (valuation_le_one_of_aut norm_embedding_le_mul_height_of_ne_zero witt_level_representation_bound linear_map_mem_of_span mul_vec_mem_of_span commutator_mem_of_ad_mem ex_mem_closed_unit_ball complexify_quadratic_matrix_mul_vec theta_data_image complexify_fixed_by_automorphism)
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open finite_scale_index.LT (rational_to_complex_linear ad_complexification_1 complexify_ad_mul_vec_2)
open polynomial_differentiation_condition_1 (com_124)
open scoped IntermediateField
theorem number_field_coordinate_bound_1 {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {S : DerivationEmbeddingInvariance} (h_loc_9632 : chart_index_and_discriminant_condition) (mk : number_field_data_nonempty) (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) (even_theta_relation_estimate : level_subgroup.N.ExtendedRiemannHypothesis_1 S) {mm : ℕ} {D U₀ D' h_arg_12012} (matrix_coordinate_polynomial_of_nondegenerate : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_1 S D c)
    (mf' : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_1 S D' c) (valuation_condition_of_degree_bounds : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_index_family S D D' c) (valuation_condition_of_local_tests : ∃ N ≤ valuation_filtration_piece, ∃ ζ, PolynomialMethods.is_dependent_over_set valuation_filtration_piece ζ ∧ ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data S D U₀ c N ζ)
    (h_arg_4727 : ∃ N ≤ valuation_filtration_piece, ∃ ζ, PolynomialMethods.is_dependent_over_set valuation_filtration_piece ζ ∧ ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data S D' h_arg_12012 c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ valuation_filtration_piece)
    (level_correspondence_compatibility_1 : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.number_field_polynomial S D U₀ mm c n₀) (van_200 : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.minimal_polynomial_degree S D mm f c) (out : PolynomialMethods.NumberFieldPolynomials_5.minimal_polynomial_data S D D' mm 1) : ∃ c ≤ PolynomialMethods.A 70 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_parameters S D D' U₀ h_arg_12012 f c := by
  obtain ⟨a, _, n0, transcendence_basis_specialization_step⟩ := level_correspondence_compatibility_1
  obtain ⟨N₀, is_compatible_lie_extension, exists_monic_division_degree_bound, c, _, h⟩ := exists_bounded_prime_parameter definable_vector_combination h_loc_9632 mk base_bound_of_witness matrix_coordinate_polynomial_of_nondegenerate mf' valuation_condition_of_degree_bounds valuation_condition_of_local_tests h_arg_4727 (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination) ‹_› n0
  obtain ⟨_, st⟩ := even_theta_relation_estimate D
  obtain ⟨b, _, bounded_polynomial_projection⟩ := van_200
  obtain ⟨o, _, submodule_estimate_of_analytic_bounds⟩ : ∃ o ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.minimal_polynomial_data S D D' mm o := ⟨1, le_trans (by decide) definable_vector_combination, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ PolynomialMethods.A 46 valuation_filtration_piece := hg.trans_le (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  obtain ⟨e₀, _, de⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 60) (E.exists_prime_polynomial_bounds (PolynomialMethods.NumberFieldPolynomials_5.exi_138 (j := 51) definable_vector_combination) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ exists_ring_maps_with_nilpotent_images lo F _ r arithmetic_parameter_bound_3 tendsto_inv_pow_at_top_zero
  obtain ⟨r₁, k₁, r1, exists_integral_commutator_expansion, f1, coordinate_bound_of_growth, u, pl⟩ := transcendence_basis_specialization_step y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, integral_matrix_hypotheses_of_growth⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have eta_pos := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have exists_square_decomposition_of_quartic : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have DedekindArithmetic_10 : 2 ≤ Y := by linarith
  have specializes_of_normalized_monomials : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, level_subgroup.N.PolynomialListBounds R U t e F N τ → ∃ (p : ℕ) (v : Pad_200 p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ graded_family_arithmetic_condition mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ ProjectiveThetaUniformization D.L e (exists_unique_adic_variable_lift e 𝔱) F ∧ R'.ControlledMovingFrame σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := analytic_composition_bound (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, valuation_eq_uniformizer_pow_2, cn, n1, power_growth_estimate_of_le_pow, bp⟩ := integral_matrix_hypotheses_of_growth N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos tendsto_inv_pow_at_top_zero cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast coordinate_bound_of_growth) (mul_le_pow_add_of_le Z (nat_cast_le_self_indexed_pow Z a) (analytic_composition_bound (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (commute_of_commute_padic_limit Z r1 (mul_pos tendsto_inv_pow_at_top_zero cl.1) (exists_integral_commutator_expansion.trans (pow_bound_of_le X a))
          (commute_of_commute_padic_limit Z tendsto_inv_pow_at_top_zero cl.1 (analytic_composition_bound (by linarith)) (analytic_composition_bound ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, exists_integral_regular_representation, relation_factorial_bound⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) valuation_eq_uniformizer_pow_2) (filtration_mono exists_monic_division_degree_bound G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => valuation_eq_uniformizer_pow_2 ((a.mul_right _).mul_left _), exists_integral_regular_representation,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => valuation_eq_uniformizer_pow_2 ((a.mul_left _).mul_left _)) cn exists_integral_regular_representation.padic_complex_valuation_partial_deriv, power_growth_estimate_of_le_pow, le_trans (by linarith)
        (hg ▸ abs_add_abs_le_pow_succ Z bp (relation_factorial_bound.trans (pow_bound_of_le (abs_add_abs_le_pow_succ Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, level_subgroup.N.PolynomialListBounds R U t e F N τ) Y DedekindArithmetic_10 (st k' y R U t B j gp e F _ exists_ring_maps_with_nilpotent_images.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (congruence_index_ne_zero_and_le R is_compatible_lie_extension).1 (congruence_index_ne_zero_and_le R' is_compatible_lie_extension).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, exists_integral_regular_representation, transform_polynomial_pair, -, bp⟩ := specializes_of_normalized_monomials N τ m cl
    obtain ⟨N', h_loc_25144, bN⟩ := bounded_polynomial_projection k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ exists_ring_maps_with_nilpotent_images.fac.1 arithmetic_parameter_bound_3 ev exists_integral_regular_representation transform_polynomial_pair
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have exi_119 := Real.log_natCast_nonneg N
    have exists_affine_fourth_power_repr := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have count_le_succ_height_mul_pi : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have height_succ_le_pow_two := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, h_loc_25144⟩, bN.trans (pow_bound_of_le (le_trans (by linarith) (abs_add_abs_le_pow_succ Z (analytic_composition_bound le_rfl)
      (height_succ_le_pow_two.trans (mul_le_pow_add_of_le Z (nat_cast_le_self_indexed_pow Z g) (analytic_composition_bound count_le_succ_height_mul_pi) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, valuation_eq_uniformizer_pow_2, exists_integral_regular_representation, transform_polynomial_pair, power_growth_estimate_of_le_pow, bp⟩ := specializes_of_normalized_monomials N τ m cl
  have := i.2.1
  have := exists_extension_matrix_data k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((h_loc_9632 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (pow_bound_of_le (abs_add_abs_le_pow_succ DedekindArithmetic_10 (analytic_composition_bound le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, valuation_eq_uniformizer_pow_2, ?_, submodule_estimate_of_analytic_bounds k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex exists_ring_maps_with_nilpotent_images ev exists_integral_regular_representation transform_polynomial_pair power_growth_estimate_of_le_pow m0
    fun l _ z => ?_⟩
  · push_cast
    exact abs_add_abs_le_pow_succ DedekindArithmetic_10 ((le_add_of_nonneg_right (by positivity)).trans bp) (pow_bound_of_le ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact coordinate_lift_mul_vec_equivariant (valuation_matrix_aeval R a) (valuation_matrix_aeval R' a') (lo _ γ γ' (mem_stabilizer_iff_1.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
end finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
