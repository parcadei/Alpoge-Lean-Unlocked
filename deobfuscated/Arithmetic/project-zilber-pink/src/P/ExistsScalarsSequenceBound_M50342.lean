import P.PrimeAndAdicEstimate_M64651
import P.DeformedAnticommutator_M25161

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
variable {S : DerivationEmbeddingInvariance}
theorem valuation_filtration_generation {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (mixed_monomial_reconstruction : adjoint_centralizer_inclusions) (weierstrass_invariants_and_torsion_mem : local_number_field_bound_1) (log : polynomial_relation_condition_18) (h_loc_9632 : chart_index_and_discriminant_condition) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) (ty : linearized_chart_valuation_condition) {D U₀}
    (gen : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_family_size D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ valuation_filtration_piece) (r2 : 2 < r₀) (exi_138 : ∀ y ∈ D.X, y ∈ derivation_residue_set U₀ → MatrixReduction.WeightedIrreducibilityBounds D r₀ y)
    (transcendence_basis_specialization_step : ∃ c, ∃ c' ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_parameter_1 S D r₀ c c') : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_index_cardinality S D U₀ c r₀ := by
  obtain ⟨c, c', _, -, transcendence_basis_specialization_step⟩ := transcendence_basis_specialization_step
  obtain ⟨b, _, adjoin_image_eq_top_of_base_change⟩ := gen
  obtain ⟨w⟩ := (base_bound_of_witness r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.eventually_common_zero_condition.1).1
  obtain ⟨g1, ⟨N, n1, power_growth_estimate_of_le_pow⟩, -⟩ := adjoin_image_eq_top_of_base_change y U t B g m
  have n0 := power_growth_estimate_of_le_pow.1
  obtain ⟨r, k₁, _, tendsto_inv_pow_at_top_zero, mul_mem_both, coordinate_bound_of_growth, scaled_product_le, h⟩ := transcendence_basis_specialization_step y k η _ t ((B + 1) * N) (exi_138 y i.1 hy) i o g1 (subalgebra_compatible_of_orthogonal (by positivity) (B + 1) (by simp) fun a =>
    (power_growth_estimate_of_le_pow.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero], h⟩) fun j => (g.block_perturbation_estimate.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have eta_pos := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  have deformed_anticommutator : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    pow_bound_of_le (le_of_eq_of_le (by push_cast; ring) (abs_add_abs_le_pow_succ (deformed_anticommutator p q) (analytic_composition_bound (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (mul_le_pow_add_of_le (deformed_anticommutator p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (pow_bound_of_le (analytic_composition_bound (a := B + 2) (by simp only [X]; linarith)) b))
        (analytic_composition_bound (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := deformed_anticommutator 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, commute_of_commute_padic_limit x0 tendsto_inv_pow_at_top_zero (by omega) (mul_mem_both.trans h0) (log_nat_le_pow x0 _), inferInstance,
    coordinate_bound_of_growth.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (h_loc_9632 k₁).2 q O σ p fun e => n ((scaled_product_le q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn integral_matrix_hypotheses_of_growth => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (mem_level_three_of_related R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ mem_stabilizer_iff_1.1 σ.2 a (l j)) (e ▸ hγ)
    ((mem_level_iff_period_congruence (by omega) hγ).1 cn) (weierstrass_invariants_and_torsion_mem D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (ad_map_eq_zero_iff w.κ).1 (derivation_frame_base_change mixed_monomial_reconstruction uniform_bounds_of_certificates g m ((integral_matrix_hypotheses_of_growth.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.eventually_common_zero_condition.1)
        ((ad_map_eq_zero_iff _).2 (ad_mul_vec_eq_zero_of_fixed hA p)) ((ad_map_eq_zero_iff _).2 (ad_mul_vec_eq_zero_of_fixed hA q)) (complex_coordinate_lift w.κ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ▸ (ad_map_eq_zero_iff _).2 p') (complex_coordinate_lift w.κ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ▸ (ad_map_eq_zero_iff _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨lt_prime_of_factorial_dvd v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (deformed_anticommutator p p.cast_nonneg)) (by omega))⟩
end finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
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
theorem exists_scalars_sequence_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {S : DerivationEmbeddingInvariance} (h_loc_9632 : chart_index_and_discriminant_condition) {D : IsHypersurfacePresentation} (matrix_coordinate_polynomial_of_nondegenerate : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_1 S D c) {ζ : ℂ} (az : PolynomialMethods.is_dependent_over_set valuation_filtration_piece ζ) : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, ∀ {y k η}, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
    ∃ (k₀ : Equ_100) (r : ℕ), k₀ ≤ k ⊔ ℚ⟮ζ⟯ ∧ ζ ∈ k₀ ∧ (S.C D).GeneratedFunctionAlgebra k₀ y ∧ (S.C D).arithmetic_point_condition k₀ y (finrank ℚ k * η) ∧ 0 < r ∧ mem_and_fixed_by_compatible_automorphisms r (BoundedAnalyticChart k₀) ∧
      Real.log r ≤ (finrank ℚ k + η + 2) ^ c := by
  obtain ⟨c, _, h⟩ := matrix_coordinate_polynomial_of_nondegenerate
  obtain ⟨a, -, r, tendsto_inv_pow_at_top_zero, u, mul_mem_both⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_log_height_bound az h_loc_9632
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  refine ⟨c + 2 * (valuation_filtration_piece * (valuation_filtration_piece * (valuation_filtration_piece * (valuation_filtration_piece + 1)) + valuation_filtration_piece)) + 1, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun {y k η} i o => ?_⟩
  obtain ⟨k₀, _, l, i', o', b⟩ := h y k η i o
  have d0 := Int.natAbs_pos.2 (discr_ne_zero k₀)
  exact ⟨k₀ ⊔ ℚ⟮ζ⟯, _, sup_le_sup_right l _, le_sup_right (a := k₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ),
    valuation_le_one_of_aut i' le_sup_left inferInstance, norm_embedding_le_mul_height_of_ne_zero o' le_sup_left le_rfl, mul_pos d0 tendsto_inv_pow_at_top_zero, valuation_parameter_mul (h_loc_9632 k₀).2 u,
    commute_of_commute_padic_limit (deformed_anticommutator k o.1) d0 tendsto_inv_pow_at_top_zero (by rwa [Nat.cast_natAbs, Int.cast_abs]) (mul_mem_both.trans (nat_cast_le_self_indexed_pow (deformed_anticommutator k o.1) _))⟩
theorem exists_bounded_prime_parameter {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {S : DerivationEmbeddingInvariance} (h_loc_9632 : chart_index_and_discriminant_condition) (mk : number_field_data_nonempty) (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) {D U₀ D' h_arg_12012} (matrix_coordinate_polynomial_of_nondegenerate : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_1 S D c)
    (mf' : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_1 S D' c) (valuation_condition_of_degree_bounds : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_index_family S D D' c) (valuation_condition_of_local_tests : ∃ N ≤ valuation_filtration_piece, ∃ ζ, PolynomialMethods.is_dependent_over_set valuation_filtration_piece ζ ∧ ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data S D U₀ c N ζ)
    (h_arg_4727 : ∃ N ≤ valuation_filtration_piece, ∃ ζ, PolynomialMethods.is_dependent_over_set valuation_filtration_piece ζ ∧ ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data S D' h_arg_12012 c N ζ) {a : ℕ} (_ : a ≤ PolynomialMethods.A 3 valuation_filtration_piece) {n₀ : ℕ} (_ : n₀ ≤ valuation_filtration_piece) (n0 : 0 < n₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ n₀ ∣ N₀ ∧ ∃ c ≤ PolynomialMethods.A 40 valuation_filtration_piece, ∀ y ∈ derivation_residue_set U₀, ∀ y' ∈ derivation_residue_set h_arg_12012, ∀ k η (k₁ : Equ_100) (r₁ : ℕ), (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
    (S.C D').GeneratedFunctionAlgebra k y' → (S.C D').arithmetic_point_condition k y' η → FiniteDimensional ℚ k₁ → mem_and_fixed_by_compatible_automorphisms r₁ (BoundedAnalyticChart k₁) →
    ∃ (k' : Equ_100) (R : PrimeAnalyticFamily (S.C D) k' y) (R' : PrimeAnalyticFamily (S.C D') k' y'), k₁ ≤ k' ∧ (S.C D).GeneratedFunctionAlgebra k' y ∧ ∀ (N r : ℕ) (Y : ℝ),
      ∀ τ ∈ K R N₀ ⊓ K R' N₀, 0 < N → 0 < r → r₁ ∣ r → finrank ℚ k + η + 2 ≤ Y → finrank ℚ ↥(k ⊔ k₁) ≤ Y ^ a → N ≤ Y →
      Real.log r ≤ Y ^ a → ∃ (p : ℕ) (v : Pad_200 p) (d d' : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, IntegralValuations_3.val_166 v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.PeriodGrowthBounds N σ τ ∧
        R.ControlledMovingFrame σ p d ∧ R'.ControlledMovingFrame σ p d' ∧ (p + (d + d') : ℝ) ≤ Y ^ c := by
  obtain ⟨N₁, _, ζ, z₁, c₁, _, n1, az, h₁⟩ := valuation_condition_of_local_tests
  obtain ⟨N₂, _, ζ', z₂, c₂, _, power_growth_estimate_of_le_pow, h_loc_1964, h₂⟩ := h_arg_4727
  obtain ⟨b₁, _, g₁⟩ := exists_scalars_sequence_bound definable_vector_combination h_loc_9632 matrix_coordinate_polynomial_of_nondegenerate z₁
  obtain ⟨b₂, _, g₂⟩ := exists_scalars_sequence_bound definable_vector_combination h_loc_9632 mf' z₂
  obtain ⟨c, _, h⟩ := valuation_condition_of_degree_bounds
  obtain ⟨w⟩ := (base_bound_of_witness 3).1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  have := IntermediateField.adjoin.finiteDimensional h_loc_1964.isIntegral
  refine ⟨9 * n₀ * (N₁ * N₂), by positivity, (dvd_mul_left _ _).mul_right _, ?_⟩
  have := (IntermediateField.finrank_sup_le _ _).trans (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.exists_log_height_bound z₁ h_loc_9632).2.1 (PolynomialMethods.NumberFieldPolynomials_5.exists_log_height_bound z₂ h_loc_9632).2.1)
  constructor
  constructor
  swap
  intro y hy y' hy' k η k₁ r₁ i o i' o' f u
  obtain ⟨k₀, t, l, z, j, q, t0, invariant_form_period, evaluate_at⟩ := g₁ i o
  obtain ⟨k₀', t', l', z', j', q', h_loc_14697, h_loc_24242, bt'⟩ := g₂ i' o'
  obtain ⟨_, _, _⟩ := And.intro i.2.1 (And.intro j.2.1 j'.2.1)
  have m : k₀ ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_left.trans le_sup_left
  have m' : k₀' ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_right.trans le_sup_left
  replace j := valuation_le_one_of_aut j m inferInstance
  replace j' := valuation_le_one_of_aut j' m' inferInstance
  replace q := norm_embedding_le_mul_height_of_ne_zero q m le_rfl
  replace q' := norm_embedding_le_mul_height_of_ne_zero q' m' le_rfl
  obtain ⟨R⟩ := mk _ _ _ _ j
  obtain ⟨R'⟩ := mk _ _ _ _ j'
  obtain ⟨r₂, tendsto_inv_pow_at_top_zero, exists_integral_commutator_expansion, n⟩ := h₁ y hy _ _ R j q (m z)
  obtain ⟨r₂', lie_representation_of_not_dvd, br', n'⟩ := h₂ y' hy' _ _ R' j' q' (m' z')
  refine ⟨_, R, R', le_sup_right, j, fun N r Y τ g is_compatible_lie_extension r1 exists_monic_division_degree_bound x coordinate_bound_of_growth bN mul_mem_both => ?_⟩
  obtain ⟨p, v, σ, cp, e, valuation_eq_uniformizer_pow_2, sum_vanishes_iff_on_uniqueness_sets, tp', cn, h_cont_50, bp⟩ := h y y' _ _ R R' w.κ (N * (9 * n₀ * (N₁ * N₂))) (t * t' * r * (r₂ * r₂')) τ j q j' q'
    (by positivity) (by positivity) (valuation_parameter_of_dvd (valuation_parameter_mul (valuation_parameter_mul invariant_form_period h_loc_24242) u) ((mul_dvd_mul_left _ exists_monic_division_degree_bound).mul_right _))
    (filtration_mono ((dvd_mul_right _ _).mul_right _) g.1) (filtration_mono ((dvd_mul_right _ _).mul_right _) g.2)
  have G := period_growth_trans (period_growth_of_dvd cn (dvd_mul_left _ _)) g.1
  have G' := period_growth_trans (period_growth_of_dvd h_cont_50 (dvd_mul_left _ _)) g.2
  obtain ⟨d, norm_sq_mul_pow_le_sum_of_squares, integral_matrix_hypotheses_of_growth⟩ := n p v σ _ cp e (fun a => valuation_eq_uniformizer_pow_2 ((a.mul_right _).mul_left _)) (period_growth_of_dvd G ((dvd_mul_right _ _).mul_left _)) sum_vanishes_iff_on_uniqueness_sets
  obtain ⟨d', exists_uniform_period_bound_1, h_arg_1314⟩ := n' p v σ _ cp e (fun a => valuation_eq_uniformizer_pow_2 ((a.mul_left _).mul_left _)) (period_growth_of_dvd G' ((dvd_mul_left _ _).mul_left _)) tp'
  refine ⟨p, v, d, d', σ, ⟨G, G'⟩, cp, e, fun a => valuation_eq_uniformizer_pow_2 ((a.mul_left _).mul_right _), period_growth_of_dvd cn (dvd_mul_right _ _), integral_matrix_hypotheses_of_growth, h_arg_1314, ?_⟩
  have eta_pos := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have DedekindArithmetic_10 := (deformed_anticommutator k eta_pos).trans x
  have e1 := abs_add_abs_le_pow_succ DedekindArithmetic_10 (le_trans (a := (finrank ℚ ↥(k₀ ⊔ k₀' ⊔ k₁) : ℝ)) (by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (sup_le (sup_le (l.trans (sup_le_sup le_sup_left le_sup_left))
      (l'.trans (sup_le_sup le_sup_left le_sup_right))) (le_sup_right.trans le_sup_left))).trans (IntermediateField.finrank_sup_le _ _))
    (mul_le_pow_add_of_le DedekindArithmetic_10 coordinate_bound_of_growth (nat_cast_le_self_indexed_pow DedekindArithmetic_10 (finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮ζ'⟯))))) (mul_le_pow_add_of_le DedekindArithmetic_10 (analytic_composition_bound (a := finrank ℚ k) (by linarith)) (analytic_composition_bound (a := η) (by linarith)))
  have e2 := abs_add_abs_le_pow_succ DedekindArithmetic_10 e1 (analytic_composition_bound DedekindArithmetic_10)
  have spe_100 := bp.trans (pow_bound_of_le (abs_add_abs_le_pow_succ DedekindArithmetic_10 (abs_add_abs_le_pow_succ DedekindArithmetic_10 (abs_add_abs_le_pow_succ DedekindArithmetic_10 e1 ((Nat.cast_mul _ _).trans_le (mul_le_pow_add_of_le DedekindArithmetic_10 (analytic_composition_bound bN) (nat_cast_le_self_indexed_pow DedekindArithmetic_10 _)))) (commute_of_commute_padic_limit DedekindArithmetic_10 (by positivity)
    (by positivity) (commute_of_commute_padic_limit DedekindArithmetic_10 (by positivity) r1 (commute_of_commute_padic_limit DedekindArithmetic_10 t0 h_loc_14697 (evaluate_at.trans (pow_bound_of_le (analytic_composition_bound x) _)) (bt'.trans (pow_bound_of_le (analytic_composition_bound x) _))) mul_mem_both)
      (commute_of_commute_padic_limit DedekindArithmetic_10 tendsto_inv_pow_at_top_zero lie_representation_of_not_dvd (exists_integral_commutator_expansion.trans (pow_bound_of_le e2 _)) (br'.trans (pow_bound_of_le e2 _))))) (analytic_composition_bound DedekindArithmetic_10)) c)
  exact abs_add_abs_le_pow_succ DedekindArithmetic_10 spe_100 (abs_add_abs_le_pow_succ DedekindArithmetic_10 (le_trans (by exact_mod_cast norm_sq_mul_pow_le_sum_of_squares) (pow_bound_of_le spe_100 c₁)) (le_trans (by exact_mod_cast exists_uniform_period_bound_1) (pow_bound_of_le spe_100 c₂)))
  exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
theorem valuation_filtration_coordinate_criterion {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {S : DerivationEmbeddingInvariance} (h_loc_9632 : chart_index_and_discriminant_condition) (mk : number_field_data_nonempty) (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (log : polynomial_relation_condition_18) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (ty : linearized_chart_valuation_condition) {D U₀}
    (matrix_coordinate_polynomial_of_nondegenerate : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_1 S D c) (valuation_condition_of_degree_bounds : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_index_family S D D c) (valuation_condition_of_local_tests : ∃ N ≤ valuation_filtration_piece, ∃ ζ, PolynomialMethods.is_dependent_over_set valuation_filtration_piece ζ ∧ ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data S D U₀ c N ζ)
    (proj_comp_smul_add : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.presentation_matrix_norm D c) : ∃ c ≤ PolynomialMethods.A 60 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.algebraic_matroid_rank_union_adjoin S D U₀ c := by
  obtain ⟨N₀, -, -, c, _, h⟩ := exists_bounded_prime_parameter definable_vector_combination h_loc_9632 mk base_bound_of_witness matrix_coordinate_polynomial_of_nondegenerate matrix_coordinate_polynomial_of_nondegenerate valuation_condition_of_degree_bounds valuation_condition_of_local_tests valuation_condition_of_local_tests (a := 1) (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination) (le_trans (by decide) definable_vector_combination) one_pos
  obtain ⟨b, _, exi_122, pj⟩ := proj_comp_smul_add
  constructor
  constructor
  swap
  intro y hy k η U i o e
  obtain ⟨k', R, R', -, -, f⟩ := h y hy y hy k η ⊥ 1 i o i o inferInstance fun q O σ _ _ _ _ => mem_stabilizer_iff_1.2 fun a u => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 u
    exact map_ratCast σ q
  have eta_pos := o.1
  have x := deformed_anticommutator k eta_pos
  rw [sup_bot_eq] at f
  obtain ⟨p, v, d, d₁, σ, -, -, -, -, -, integral_matrix_hypotheses_of_growth, -, bp⟩ := f 1 1 _ 1 (one_mem _) one_pos one_pos dvd_rfl le_rfl (analytic_composition_bound (by linarith))
    (by push_cast; linarith) (log_nat_le_pow x 1)
  have p0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨p', v', d', d₂, σ', -, -, -, valuation_eq_uniformizer_pow_2, -, h_arg_1314, -, bp'⟩ := f 1 p (finrank ℚ k + η + 2 + p) 1 (one_mem _) one_pos v.hp.1.pos (one_dvd _)
    (by linarith) (analytic_composition_bound (by linarith)) (by push_cast; linarith) (analytic_composition_bound ((Real.log_le_self p0).trans (by linarith)))
  have t := (uniform_bounds_of_certificates D U y e.1).1
  obtain ⟨⟨N, exi_145⟩, dp, -⟩ := count_le_succ_height_mul_pi D _ y t.1
  obtain ⟨P, hP⟩ := (dp N).1 exi_145
  have is_compatible_lie_extension : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 exi_145.1.ne'
  have key : ∀ {p d : ℕ} (d' : ℕ) {σ} (l : ℕ) [Fact l.Prime], R.ControlledMovingFrame σ p d → l ≠ p → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖((N : ℚ) : ℚ_[l])‖
      ((((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • pairing_condition_of_abs_det_le P).map (Rat.castHom _)) := fun {p d} d' σ l _ integral_matrix_hypotheses_of_growth a i j => by
    obtain ⟨w⟩ := (base_bound_of_witness l).1
    obtain ⟨A, hA⟩ := (log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l σ)).1
    have := pj U y _ w.toVal d N P t (ty D U y e).1 ((integral_matrix_hypotheses_of_growth.2 l w A a hA).2 U e) (integral_matrix_hypotheses_of_growth.2 l w A a hA).1 hP i j
    rw [← map_natCast w.κ N, w.nm, Matrix.smul_apply, map_apply, ← map_natCast w.κ, ← map_intCast w.κ, smul_eq_mul, ← map_mul, w.nm] at this
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[l] (d' ^ 2))).trans
      (this.trans_eq (by simp)))
    rw [← norm_mul]
    change ‖(((b * d ^ 2 * d' ^ 2 : ℕ) * (P i j : ℚ) : ℚ) : ℚ_[l])‖ = _
    congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (local_bounds_iff_integral_multiple (A := ((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • pairing_condition_of_abs_det_le P) N is_compatible_lie_extension fun _ => rfl).1 fun l => by
    by_cases a : l.1 = p
    · exact mul_right_comm b (d' ^ 2) _ ▸ key d l h_arg_1314 fun a' => valuation_eq_uniformizer_pow_2 (a' ▸ a ▸ dvd_rfl)
    · exact key d' l integral_matrix_hypotheses_of_growth a
  have := integral_matrix_hypotheses_of_growth.1
  have := h_arg_1314.1
  refine ⟨b * d ^ 2 * d' ^ 2, subalgebra_compatible_of_orthogonal (by positivity) (_ / N) (div_mul_cancel₀ _ is_compatible_lie_extension) fun a => ⟨_, A *ᵥ a, ?_, hP.2 a⟩, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ is_compatible_lie_extension, local_approximation_bound.int_mul_vec_cast_rat, local_approximation_bound.int_mul_vec_cast_rat, ← smul_mulVec, ← smul_mulVec, hA]; rfl
  have u : ∀ a b c : ℕ, (a : ℝ) ≤ a + (b + c) ∧ (b : ℝ) ≤ a + (b + c) := fun a b c => by
    exact_mod_cast (by omega : a ≤ a + (b + c) ∧ b ≤ a + (b + c))
  push_cast
  exact mul_le_pow_add_of_le x (mul_le_pow_add_of_le x (nat_cast_le_self_indexed_pow x b) (pow_bound_of_le ((u ..).2.trans bp) 2)) (pow_bound_of_le (((u ..).2.trans bp').trans (pow_bound_of_le (abs_add_abs_le_pow_succ x (analytic_composition_bound le_rfl) ((u ..).1.trans bp)) c)) 2)
  exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
theorem polynomial_generation_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {S : DerivationEmbeddingInvariance} (h_loc_9632 : chart_index_and_discriminant_condition) (mk : number_field_data_nonempty) (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) (even_theta_relation_estimate : ExtendedRiemannHypothesis_1 S) {D U₀ D' h_arg_12012} (matrix_coordinate_polynomial_of_nondegenerate : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_1 S D c)
    (mf' : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_1 S D' c) (valuation_condition_of_degree_bounds : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_index_family S D D' c) (valuation_condition_of_local_tests : ∃ N ≤ valuation_filtration_piece, ∃ ζ, PolynomialMethods.is_dependent_over_set valuation_filtration_piece ζ ∧ ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data S D U₀ c N ζ)
    (h_arg_4727 : ∃ N ≤ valuation_filtration_piece, ∃ ζ, PolynomialMethods.is_dependent_over_set valuation_filtration_piece ζ ∧ ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data S D' h_arg_12012 c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ valuation_filtration_piece)
    (level_correspondence_compatibility_1 : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_index_cardinality S D U₀ c n₀) (van_200 : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_parameter S D f c) (out : PolynomialMethods.NumberFieldPolynomials_5.paired_analytic_differentiability S D D' 1) : ∃ c ≤ PolynomialMethods.A 70 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_parameters S D D' U₀ h_arg_12012 f c := by
  obtain ⟨a, _, n0, transcendence_basis_specialization_step⟩ := level_correspondence_compatibility_1
  obtain ⟨N₀, is_compatible_lie_extension, exists_monic_division_degree_bound, c, _, h⟩ := exists_bounded_prime_parameter definable_vector_combination h_loc_9632 mk base_bound_of_witness matrix_coordinate_polynomial_of_nondegenerate mf' valuation_condition_of_degree_bounds valuation_condition_of_local_tests h_arg_4727 (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination) ‹_› n0
  obtain ⟨_, st⟩ := even_theta_relation_estimate D
  obtain ⟨b, _, bounded_polynomial_projection⟩ := van_200
  obtain ⟨o, _, submodule_estimate_of_analytic_bounds⟩ : ∃ o ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.paired_analytic_differentiability S D D' o := ⟨1, le_trans (by decide) definable_vector_combination, out⟩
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
  have specializes_of_normalized_monomials : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, PolynomialListBounds R U t e F N τ → ∃ (p : ℕ) (v : Pad_200 p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ frobenius_family_compatibility (S.C D) y U t v E x w 𝔱 δ₀ ∧ ProjectiveThetaUniformization D.L e (exists_unique_adic_variable_lift e 𝔱) F ∧ R'.ControlledMovingFrame σ p d ∧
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
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => valuation_eq_uniformizer_pow_2 ((a.mul_left _).mul_left _)) cn exists_integral_regular_representation, power_growth_estimate_of_le_pow, le_trans (by linarith)
        (hg ▸ abs_add_abs_le_pow_succ Z bp (relation_factorial_bound.trans (pow_bound_of_le (abs_add_abs_le_pow_succ Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, PolynomialListBounds R U t e F N τ) Y DedekindArithmetic_10 (st k' y R U t B j gp e F _ exists_ring_maps_with_nilpotent_images.fac.1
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
