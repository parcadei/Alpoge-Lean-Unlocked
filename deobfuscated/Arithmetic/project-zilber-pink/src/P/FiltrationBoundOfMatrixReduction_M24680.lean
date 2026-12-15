import P.ReductionBounds_M55320
import P.ValuationSpecializationOfIntegralGener_M71708

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.T
open Matrix finite_scale_index.idempotent_component_hom.Q finite_scale_index.polynomial_differential_condition_15.K
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over bounded_presentation_embedding valuative_differential_condition BoundedArithmeticTheta BoundedAlgebraicInteger bounded_complex_family LieFactorIsomorphism TaggedMatrixPreservation coordinate_set_bound_1 GermExpressionBound determinant_product_equations rational_matrix_bound_2 matrix_sequence_congruence CompatibleLieEmbedding)
open polynomial_differentiation_condition_1 (AffineLieMorphism Span LieEndomorphismCompatibility)
open is_adjoint_weight_basis.Int_101 (matrix_condition_mono det_den_mul_1 germ_bound_of_dvd)
open W.PolynomialDifferentials_4 (polynomial_differentiation_property)
section
variable (D₀ : IsHypersurfacePresentation) (y₀ : complex_coordinate_condition D₀.n ℝ) (t₀ : Fin 2 → transform_compatible D₀.n ℚ) (n w₀ : ℕ)
def matrix_family := PolynomialMethods.NumberFieldPolynomials_5.norm_bound_high_imaginary fun h : is_adjoint_weight_basis.even_theta_independence ∧ polynomial_differentiation_condition_1.ValuationPullbackBounds D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n
def matrix_entry_bound_1 (c : ℕ) := PolynomialMethods.NumberFieldPolynomials_5.norm_bound_high_imaginary (fun h : polynomial_differentiation_condition_1.valuation_extension_assumption ∧ 0 < w₀ ∧ polynomial_differentiation_condition_1.CutOutInWeight_1 D₀ y₀ t₀ => h.1 w₀ h.2.1 D₀ y₀ t₀ h.2.2 n) c ()
def bounded_matrix_family (c : ℕ) := PolynomialMethods.NumberFieldPolynomials_5.norm_bound_high_imaginary (fun h : polynomial_differentiation_condition_1.analytic_differential_criterion ∧ polynomial_differentiation_condition_1.CutOutInWeight_1 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def matrix_index_set (c : ℕ) := PolynomialMethods.NumberFieldPolynomials_5.norm_bound_high_imaginary (fun h : is_adjoint_weight_basis.analytic_differentiability_hypothesis_2 ∧ polynomial_differentiation_condition_1.CutOutInWeight_1 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def matrix_finset := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : W.analytic_continuation_hypothesis => h n
def finite_index_family := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : valuation_subring_cover_condition => h n
def augmented_witt_lift_evaluation_condition := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : W.intermediate_field_valuation_condition_73 => h n
def finite_matrix_family := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_differentiation_condition_1.valuation_frame_condition_3 => h n
def matrix_support := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : is_adjoint_weight_basis.prime_power_window_integral_polynomial_condition => h n
variable {D₀}
def matrix_index_set_1 := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : SmallParameterValuation t₀ n w₀ => h
def matrix_entry_family := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : paired_representation_integral_matrix_condition t₀ n => h
def matrix_support_set := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : matrix_regularity t₀ n w₀ => h
def matrix_partial_sum := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : period_block_projection t₀ n w₀ => h
def valuation_extension_at_parameters := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : irreducibility_valuation_extension_condition t₀ n w₀ => h
def matrix_parameters := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : theta_matrix_compatibility t₀ n w₀ => h
end
theorem column_factorization_growth_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {C a : ℕ} (p : C + 6 ≤ valuation_filtration_piece) (q : a ≤ valuation_filtration_piece) (k : ℕ) : ∃ c ≤ PolynomialMethods.A (2 * k + 3) valuation_filtration_piece, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (exists_column_submatrix_factorization C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, show _ ≤ PolynomialMethods.A 3 valuation_filtration_piece from by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun X L l => le_trans (by
      rw [exists_column_submatrix_factorization]; push_cast; linarith [Nat.ceil_lt_add_one l]) (add_two_pow_le_pow (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, u₀, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 2 * k + 3 + 1) definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) u₀) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound p), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (uniform_polynomial_relations t 7) (zero_le_one.trans u)
    rw [exists_column_submatrix_factorization, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end finite_scale_index.polynomial_differential_condition_15.T
namespace finite_scale_index.polynomial_differential_condition_15.T
open Matrix finite_scale_index.idempotent_component_hom.Q finite_scale_index.polynomial_differential_condition_15.K
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition BoundedAlgebraicInteger bounded_complex_family LieFactorIsomorphism TaggedMatrixPreservation coordinate_set_bound_1 determinant_product_equations CompatibleLieEmbedding integral_matrix_candidates Int compatible_level_coordinates analytic_map_differential_bound analytic_continuation_hypothesis differential_anticommutes_with_action)
open polynomial_differentiation_condition_1 (ValuationPullbackBounds CutOutInWeight_1)
open polynomial_differentiation_condition_1.J (filtered_section_one_iff filtered_section_inf field_tower_polynomial_criterion)
variable {D₀ : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D₀.n ℝ} {t₀ : Fin 2 → transform_compatible D₀.n ℚ} {n w₀ : ℕ}
theorem exists_reduced_matrix_witness {valuation_filtration_piece : ℕ} (h : ∃ c ≤ valuation_filtration_piece, matrix_family D₀ y₀ t₀ n c w₀) : ∃ c ≤ valuation_filtration_piece, matrix_index_set_1 t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun D ι X t M ⟨a1, a2, a3, le_one_sub_inv_mul, m0, ad_cube_apply_eq_ad_apply, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 le_one_sub_inv_mul M w B m0 ad_cube_apply_eq_ad_apply d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, filtered_section_one_iff.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    coordinate_bound_mono_1 (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem exists_bounded_matrix_family_1 {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (exists_integral_commutator_expansion : unit_valuation_locus_realization) (_ : n ≤ valuation_filtration_piece) (h : ∃ c ≤ valuation_filtration_piece, bounded_matrix_family D₀ y₀ t₀ n c) : ∃ c ≤ PolynomialMethods.A 5 valuation_filtration_piece, matrix_entry_family t₀ n c := by
  obtain ⟨c, _, -, h⟩ := h
  refine ⟨c + n ^ 2, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun s q D ι t M ⟨a1, a2, a3, le_one_sub_inv_mul, m0, _, l, _⟩ P ⟨k, transcendence_basis_specialization_step, v, f, nz, p⟩ => ⟨{y | power_series_evaluation_condition D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j euler_derivation_extension g fg z => det_pow_mul_prod_det_eq exists_integral_commutator_expansion fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 le_one_sub_inv_mul _ _ _ (s 2) _
      (field_tower_polynomial_criterion L.canonical_heights m0) ?_ (filtered_section_inf (tripotent_decomposition_mul fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.matrix_evaluations_eq_on_domain 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem exists_small_parameter_witness {valuation_filtration_piece : ℕ} (h : ∃ c ≤ valuation_filtration_piece, matrix_entry_bound_1 D₀ y₀ t₀ n w₀ c) (zp : SmallParameterValuation t₀ n w₀) : ∃ c ≤ valuation_filtration_piece, matrix_support_set t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, m0, ad_cube_apply_eq_ad_apply, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 le_one_sub_inv_mul M m0 ad_cube_apply_eq_ad_apply
  have e' : ∀ r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), GaloisRigidEquations D M w z → TaggedMatrixPreservation D M w z (s 1) := fun r z b =>
    tagged_preservation_mono (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem exists_bounded_specialized_family {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (exists_integral_commutator_expansion : unit_valuation_locus_realization) (zp : ∃ c ≤ valuation_filtration_piece, matrix_index_set_1 t₀ n w₀ c) (matrix_transform_bound_mono_1 : ∃ c ≤ valuation_filtration_piece, matrix_entry_family t₀ n c) : ∃ c ≤ PolynomialMethods.A 5 valuation_filtration_piece, matrix_partial_sum t₀ n w₀ c := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C, _, matrix_transform_bound_mono_1⟩ := matrix_transform_bound_mono_1
  refine ⟨c + C, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun s q D ι t M a w P d l nz p => ?_⟩
  have exists_uniform_length_of_degree_growth := a.2.2.2.2.2.2.1
  have := q.matrix_evaluations_eq_on_domain 0 1
  have := q.matrix_evaluations_eq_on_domain 1 2
  have := q.matrix_evaluations_eq_on_domain 2 3
  have := q.matrix_evaluations_eq_on_domain 3 5
  obtain ⟨r, u, b, z⟩ := zp D ι _ t M a w (s 5) d
  have := q.p 1 2 (a := s 0 + M + w + 2) (c := c) (by omega)
  obtain ⟨S, h1, h2⟩ := matrix_transform_bound_mono_1 _ (q.valuation_of_directional_difference 3).exi_145 D ι t M (a.mono (show s 0 ≤ s 3 by omega)) _ ((p.eve_100 exists_integral_commutator_expansion z).projective_point_condition_mono dvd_rfl le_rfl
    (show _ ≤ s 3 by omega) fun _ _ => id)
  refine ⟨r, u, S, b, h1, fun y m => ⟨(h2 y m).2.1, coordinate_bound_mono_1 ((h2 y m).2.2 fun o => ?_) (Nat.cast_le.2 (q.p 5 6 (by omega)))⟩⟩
  obtain ⟨f, f1, f2⟩ := nz y (h1.1 m)
  obtain ⟨x, e⟩ := b.2.2 f f1
  exact f2 ((e y (h1.1 m)).trans (by rw [o, dotProduct_zero]))
theorem combine_specialized_matrix_bounds {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (exists_integral_commutator_expansion : unit_valuation_locus_realization) (h : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.number_field_polynomial_bound.matrix_index_family n c) (zp : SmallParameterValuation t₀ n w₀) (em : ∃ c ≤ valuation_filtration_piece, matrix_support_set t₀ n w₀ c)
    (eva_110 : ∃ c ≤ valuation_filtration_piece, matrix_partial_sum t₀ n w₀ c) : ∃ c ≤ PolynomialMethods.A 5 valuation_filtration_piece, valuation_extension_at_parameters t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, em⟩ := em
  obtain ⟨C', _, eva_110⟩ := eva_110
  refine ⟨c + C + C', by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun s q D ι t M a k k' m m' A b M' Δ com_109 d l fa antilinear_part_eq matrix_directional_derivative ia p => ?_⟩
  have exists_uniform_length_of_degree_growth := a.2.2.2.2.2.2.1
  have := q.matrix_evaluations_eq_on_domain 0 1
  have := q.matrix_evaluations_eq_on_domain 1 6
  obtain ⟨w, iterated_directional_deriv, -, e⟩ := em s q.exi_145 D ι t M a
  obtain ⟨r, z, exists_common_pullback_ring, -⟩ := zp.choose_spec D ι _ t M a w 0 iterated_directional_deriv
  obtain ⟨r', u, S, bu, matrix_transform_bound_mono_1, hp⟩ := eva_110 s q.exi_145 D ι t M a (k * k') _ (d.mul_left k) (q.m 0 1 (by omega) (by omega)) (exists_nonvanishing_form_mul_weight antilinear_part_eq matrix_directional_derivative k) p
  obtain ⟨d, ρ, d0, hz, exists_ring_maps_with_nilpotent_images⟩ := h D r M w z (s 1) a.2.1 (by omega) (e r z exists_common_pullback_ring) k k' m m' r' A b u S (s 6) (Nat.cast_nonneg _) com_109
    antilinear_part_eq.pos.2.2.2.1 (by omega) (coordinate_bound_antitone matrix_transform_bound_mono_1 (q.p 1 3 (by omega))) fa (fun i => orthogonal_decomposition_of_dvd (antilinear_part_eq.exists_valuation_comparison_family i) matrix_directional_derivative) bu.1 bu.iff
    (fun i => ⟨ia _ (bu.2.1 i), antilinear_part_eq.int M k _ a.2.2.2.2.1 (by rw [mul_comm]; exact bu.2.1 i)⟩) (compatible_level_coordinates_reindex exists_integral_commutator_expansion antilinear_part_eq)
    (fun _ => tagged_coordinates_ne_zero antilinear_part_eq) fun y m => ⟨(hp y m).1.1, (hp y m).1.2, (hp y m).2⟩
  have : ((s 1 : ℝ) + s 6 + 2) ^ c ≤ s 7 := by exact_mod_cast q.p 6 7 (a := s 1 + s 6 + 2) (by omega)
  exact ⟨d, ρ, d0, W.IntegralLinearIndependence.mono hz this, lie_factor_isomorphism_mono exists_ring_maps_with_nilpotent_images this⟩
theorem exists_uniform_matrix_witness {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (exists_integral_commutator_expansion : unit_valuation_locus_realization) (h : ∃ c ≤ valuation_filtration_piece, matrix_finset n c) (eva_110 : ∃ c ≤ valuation_filtration_piece, matrix_partial_sum t₀ n w₀ c) : ∃ c ≤ PolynomialMethods.A 5 valuation_filtration_piece, matrix_parameters t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, eva_110⟩ := eva_110
  refine ⟨c + C, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun s q D ι t M a w r z d e p => ?_⟩
  obtain ⟨β, b⟩ := (exists_integral_commutator_expansion D).1
  have exi_145 : differential_anticommutes_with_action D ≤ s 0 := le_trans (by simpa using b.1.fintype_card_le_finrank) (a.2.1.trans a.2.2.2.2.2.2.2)
  have lw := le_self_add.trans e.pos.2.2.2.2
  have := q.matrix_evaluations_eq_on_domain 0 6
  obtain ⟨r', u, S, bu, matrix_transform_bound_mono_1, hp⟩ := eva_110 s q.exi_145 D ι t M a (w * (w * (differential_anticommutes_with_action D + 1) + 1)) _ (d.mul_right _)
    (calc _ ≤ s 0 * (s 0 * (s 0 + 1) + 1) := by gcongr
      _ ≤ (s 0 + 1) ^ 3 := Nat.le.intro (k := 2 * s 0 ^ 2 + 2 * s 0 + 1) (by ring)
      _ ≤ _ := q.p 0 1 (by omega)) (by rw [mul_comm]; exact exists_nonvanishing_form_mul_weight e dvd_rfl _) p
  obtain ⟨lam, h⟩ := h D r M w z (s 0) a.2.1 a.2.2.2.2.2.2.1 e r' u β (s 3) S (s 6) (Nat.cast_nonneg _) b (q.p 0 3 (by omega)) matrix_transform_bound_mono_1
    bu.1 bu.iff hp
  exact ⟨β, lam, compatible_lie_embedding_mono h le_rfl (by exact_mod_cast q.p 6 7 (a := s 0 + s 6 + 2) (by omega))⟩
theorem matrix_witness_bound_of_coefficients {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {S : DerivationEmbeddingInvariance} (exists_integral_commutator_expansion : unit_valuation_locus_realization) (bounded_complexity_polynomial_locus : polynomial_differentiation_condition_1.theta_relation_condition_2 S) (b₀ : polynomial_differentiation_condition_1.ContainsSpecialLinear_1 D₀) (zp : ∃ c ≤ valuation_filtration_piece, matrix_index_set_1 t₀ n w₀ c) {C₁ : ℕ} (_ : C₁ ≤ valuation_filtration_piece)
    (matrix_transform_bound_mono_1 : matrix_entry_family t₀ n C₁) (em : ∃ c ≤ valuation_filtration_piece, matrix_support_set t₀ n w₀ c) (derivation_residue_set : ∃ c ≤ valuation_filtration_piece, valuation_extension_at_parameters t₀ n w₀ c) (lm : ∃ c ≤ valuation_filtration_piece, matrix_parameters t₀ n w₀ c) :
    ∃ C ≤ PolynomialMethods.A 5 valuation_filtration_piece, C₁ ≤ C ∧ polynomial_pair_relation t₀ n w₀ S C := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C₂, _, em⟩ := em
  obtain ⟨C₃, _, derivation_residue_set⟩ := derivation_residue_set
  obtain ⟨C₄, _, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, by omega, fun D ι Y t M a => ?_⟩
  obtain ⟨r, q, rfl, ge⟩ : ∃ r, IteratedIdealBounds (c + C₁ + C₂ + C₃ + C₄) r ∧ r 0 = Y ∧
      ∀ s, IteratedIdealBounds (c + C₁ + C₂ + C₃ + C₄) s → Y ≤ s 0 → ∀ k, r k ≤ s k := ⟨exists_column_submatrix_factorization _ Y, column_factorization_ideal_bounds, rfl, fun _ => IteratedIdealBounds.finrank_le_sum_local_contributions⟩
  have exists_uniform_length_of_degree_growth := a.2.2.2.2.2.2.1
  obtain ⟨w, d, lw, e⟩ := em r q.exi_145 D ι t M a
  obtain ⟨m, z, b, p⟩ := zp D ι _ t M a w (r 7) d
  have specialize_integer_variables := e m z b
  have wei_121 := specialize_integer_variables.pos.2.2.2.1
  have := specialize_integer_variables.pos.2.2.2.2
  have := q.matrix_evaluations_eq_on_domain 0 1
  have := q.matrix_evaluations_eq_on_domain 1 2
  have := q.matrix_evaluations_eq_on_domain 2 3
  have := q.matrix_evaluations_eq_on_domain 2 4
  have := q.matrix_evaluations_eq_on_domain 4 7
  have mul_106 := q.p 1 2 (a := r 0 + M + w + 2) (c := c) (by omega)
  replace p : PolynomialExpressionBound D t M (r 7) (r 2) fun y => bounded_complex_family (r 8) (z y) := p.projective_point_condition_mono dvd_rfl le_rfl mul_106 fun y m h =>
    coordinate_bound_mono_1 (h (tagged_coordinates_ne_zero specialize_integer_variables m)) (Nat.cast_le.2 (q.p 7 8 (by omega)))
  have a2 := a.mono (show r 0 ≤ r 2 by omega)
  have key : ∀ s, IteratedIdealBounds (c + C₁ + C₂ + C₃ + C₄) s → r 0 ≤ s 0 → PolynomialExpressionBound D t M (s 0) (r 2) fun y => bounded_complex_family (s 10) (z y) := fun s q' l => by
    have g := ge s q' l
    have := g 1
    have := q'.matrix_evaluations_eq_on_domain 0 1
    have := q'.matrix_evaluations_eq_on_domain 1 7
    have := q'.matrix_evaluations_eq_on_domain 7 8
    have := q'.matrix_evaluations_eq_on_domain 9 10
    have := q'.m 8 9 (a := w) (b := s 8) (by omega) (by omega)
    obtain ⟨m', z', b', p'⟩ := zp D ι _ t M a w (s 7) d
    have h_loc_5276 := e m' z' b'
    have := h_loc_5276.pos.2.2.2.2
    replace p' : PolynomialExpressionBound D t M (s 7) (r 2) fun y => bounded_complex_family (s 8) (z' y) := p'.projective_point_condition_mono dvd_rfl le_rfl mul_106 fun y m h =>
      coordinate_bound_mono_1 (h (tagged_coordinates_ne_zero h_loc_5276 m)) (Nat.cast_le.2 (q'.p 7 8 (by omega)))
    obtain ⟨δ, ρ, δ0, -, exists_ring_maps_with_nilpotent_images⟩ := derivation_residue_set _ (q.exists_iterate_close_to_constant q' g 2 2).exi_145 D ι t M a2 w w m m' z z' M _ wei_121 d (show _ ≤ r 2 by omega) specialize_integer_variables.exists_valuation_comparison_family h_loc_5276 dvd_rfl
      (fun f => specialize_integer_variables.int M w f a.2.2.2.2.1) ((p.eve_100 exists_integral_commutator_expansion (p'.projective_point_condition_mono dvd_rfl (g 7) le_rfl fun _ _ => id)).projective_point_condition_mono dvd_rfl le_rfl
        (show _ ≤ r 3 by omega) fun y _ h => ⟨coordinate_bound_mono_1 h.1 (Nat.cast_le.2 (g 8)), h.2⟩)
    exact p'.projective_point_condition_mono dvd_rfl (by omega) le_rfl fun y m h => coordinate_bound_mono_1 (bounded_complex_family_of_smul (bounded_complex_family_add_weighted (B := s 9) exists_ring_maps_with_nilpotent_images δ0 wei_121 (by positivity) m h))
      (by exact_mod_cast (show s 9 + w * s 8 ≤ s 10 by omega))
  obtain ⟨A, h1, h2⟩ := matrix_transform_bound_mono_1 _ (q.valuation_of_directional_difference 2).exi_145 D ι t M a2 _ (p.projective_point_condition_mono dvd_rfl (show r 4 ≤ _ by omega) le_rfl fun _ _ => id)
  refine ⟨w, m, z, d, bounded_complexity_polynomial_locus D M w m z _ A _ (polynomial_differentiation_condition_1.J.exi_138 b₀ a.2.2.1) specialize_integer_variables b.2 (coordinate_bound_antitone h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, PolynomialExpressionBound D t M (s i) (s 2) fun y => bounded_complex_family (s (i + 10)) (z y) := fun i => (key _ (q'.valuation_of_directional_difference i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.matrix_evaluations_eq_on_domain 0 (i + 1))]))).projective_point_condition_mono dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := tagged_preservation_mono specialize_integer_variables (ge s q' l 1)
  have := q'.matrix_evaluations_eq_on_domain 0 1
  exact ⟨e1, lm _ (q'.exists_iterate_close_to_constant q' (fun _ => le_rfl) 1 10).exi_145 D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩
end finite_scale_index.polynomial_differential_condition_15.T
namespace finite_scale_index.polynomial_differential_condition_15.T
open Matrix finite_scale_index.idempotent_component_hom.Q finite_scale_index.polynomial_differential_condition_15.K
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition BoundedAlgebraicInteger bounded_complex_family LieFactorIsomorphism TaggedMatrixPreservation determinant_product_equations theta_valuation_condition intermediate_field_valuation_condition_73 AnalyticLocalSection)
open polynomial_differentiation_condition_1 (CutOutInWeight_1)
open polynomial_differentiation_condition_1.J (filtered_section_one_iff)
variable {D₀ : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D₀.n ℝ} {t₀ : Fin 2 → transform_compatible D₀.n ℚ} {n w₀ C₀ : ℕ} {S : DerivationEmbeddingInvariance}
theorem filtration_bound_of_matrix_reduction {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (exists_integral_commutator_expansion : unit_valuation_locus_realization) (bounded_relation_complexity_of_section_coordinate : theta_valuation_condition S) (hk : ∃ c ≤ valuation_filtration_piece, augmented_witt_lift_evaluation_condition n c) (measure_estimate_of_continuous_graph : ∃ c ≤ valuation_filtration_piece, matrix_index_set D₀ y₀ t₀ n c)
    (iterated_directional_deriv : ∃ c ≤ valuation_filtration_piece, matrix_support n c) (cut : CutOutInWeight_1 D₀ y₀ t₀) (derivation_residue_set : ∃ c ≤ valuation_filtration_piece, valuation_extension_at_parameters t₀ n w₀ c) (_ : C₀ ≤ valuation_filtration_piece) (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation t₀ n w₀ S C₀) : ∃ C ≤ PolynomialMethods.A 5 valuation_filtration_piece, C₀ ≤ C ∧ ∀ s, IteratedIdealBounds C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : IsHypersurfacePresentation) p q, period_map_absolute_value_bound t₀ n D ι (s 0) t M → PairedRepresentationBounds w₀ S C₀ D t M (s 0) w z → period_map_absolute_value_bound t₀ n D' ι' (s 0) t' M' →
      PairedRepresentationBounds w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → valuative_differential_condition E → E.n = D.n → bounded_presentation_embedding D' E p 1 (s 1) →
      (∀ eigenspace_inf_finrank_bound y, determinant_product_equations E p t' eigenspace_inf_finrank_bound → power_series_evaluation_condition D' t' (s 11) y → power_series_evaluation_condition E eigenspace_inf_finrank_bound (s 12) (aeval_eq_zero_iff_of_prime_relation p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', IteratedIdealBounds C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger (s' 5) d ∧ ∀ η, E.OrderedFamilyIso D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.DifferentiablePointGerm j ∧
            LieFactorIsomorphism D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (aeval_eq_zero_iff_of_prime_relation (η * p) y)) z' := by
  obtain ⟨c₁, x₁, hk⟩ := hk
  obtain ⟨c₂, x₂, -, measure_estimate_of_continuous_graph⟩ := measure_estimate_of_continuous_graph
  obtain ⟨c₃, x₃, iterated_directional_deriv⟩ := iterated_directional_deriv
  obtain ⟨C₁, x₄, derivation_residue_set⟩ := derivation_residue_set
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, by omega, ?_⟩
  clear x₁ x₂ x₃ x₄
  intro s Q D ι t M w r z D' ι' t' M' w' r' z' E p q a g a' g' e0 affine_product_remainder_le en bp up q0 lq
  obtain ⟨-, exi_145, h_arg_3978, -, -, -, exists_uniform_length_of_degree_growth, ln⟩ := a
  obtain ⟨h_loc_15413, h_loc_14549, h_arg_117, ex', h_lt_644, -, h_le_7753, -⟩ := a'
  have := Q.matrix_evaluations_eq_on_domain 0 1
  have := Q.matrix_evaluations_eq_on_domain 1 2
  have := Q.matrix_evaluations_eq_on_domain 2 3
  have := Q.matrix_evaluations_eq_on_domain 3 4
  have := Q.matrix_evaluations_eq_on_domain 4 5
  have := Q.matrix_evaluations_eq_on_domain 5 6
  have := Q.matrix_evaluations_eq_on_domain 6 7
  have := Q.matrix_evaluations_eq_on_domain 7 12
  have := Q.matrix_evaluations_eq_on_domain 12 18
  have := Q.matrix_evaluations_eq_on_domain 18 21
  have := Q.matrix_evaluations_eq_on_domain 21 23
  have := Q.matrix_evaluations_eq_on_domain 23 24
  have : 3 ≤ s 1 := le_trans (by norm_num) (Q.p 0 1 (a := 2) (c := 2) (by omega))
  have le := Nat.div_le_self D.n D'.n
  obtain ⟨eigenspace_inf_finrank_bound, h_loc_6950⟩ := is_adjoint_weight_basis.Int_101.integral_derivative_bound_holds D' E p 1 (s 1) t' h_loc_15413 affine_product_remainder_le bp fun i => (ex' i).2
  have adjoint_intertwining_eq : period_map_absolute_value_bound t₀ n E (p * ι') (s 1) eigenspace_inf_finrank_bound 3 := ⟨affine_product_remainder_le, en.trans_le exi_145, theta_separation_mono (bounded_embedding_comp h_loc_15413 h_arg_117 bp) (by omega) le_rfl, fun i => ⟨by
    rw [← Matrix.mul_assoc, (h_loc_6950 i).1, Matrix.mul_assoc, (ex' i).1, Matrix.mul_assoc], (h_loc_6950 i).2⟩, three_pos, dvd_rfl, this, by omega⟩
  obtain ⟨h_mem_747, coordinate_matrix_linear_map_2, h_le_963, -, h_arg_9901, pow_mul_pow_mem⟩ := g_of_lefschetz_and_symmetric_operators E _ _ _ _ adjoint_intertwining_eq
  obtain ⟨odd_box_size_mul_square, ⟨h_arg_6894, lE, LE⟩, pE⟩ := pow_mul_pow_mem _ (Q.valuation_of_directional_difference 1).exi_145 le_rfl
  obtain ⟨lie_derivation_defects, ⟨β, lam, analytic_line_restriction⟩, -⟩ := g.2.2 _ (Q.valuation_of_directional_difference 1).exi_145 (show s 0 ≤ s 1 by omega)
  obtain ⟨h_arg_8442, -, h_arg_8933⟩ := g'.2.2 s Q.exi_145 le_rfl
  obtain ⟨k, transcendence_basis_specialization_step, v, subspace_discrepancy, integral_field_realization_norm_of_coords, wed_100⟩ : PolynomialExpressionBound E eigenspace_inf_finrank_bound 3 (s 13) (s 3) fun y => bounded_complex_family (s 23) (h_le_963 y) := pE 12
  change TaggedMatrixPreservation E 3 h_mem_747 h_le_963 (s 2) at odd_box_size_mul_square
  change TaggedMatrixPreservation D M w z (s 2) at lie_derivation_defects
  obtain ⟨A, iA, n746359⟩ := measure_estimate_of_continuous_graph E _ _ eigenspace_inf_finrank_bound affine_product_remainder_le adjoint_intertwining_eq.2.1 adjoint_intertwining_eq.2.2.1 adjoint_intertwining_eq.2.2.2.1 (E.norm_kronecker_eq_mul 3) 1 k v ⟨le_rfl, by simp, by simp⟩ ⟨filtered_section_one_iff.2 subspace_discrepancy, integral_field_realization_norm_of_coords⟩
  replace iA : polynomial_differentiation_condition_1.LieEndomorphismCompatibility E (s 4) A := ⟨iA.1, iA.2.1, is_adjoint_weight_basis.Int_101.matrix_condition_mono iA.2.2 (Q.p 3 4 (by omega))⟩
  have exists_kernel_vector_detecting_rows := bp.2.2.2.2.1
  have self_pairing_eq_one_of_not_isomorphic := h_arg_3978.2.2.2.2.1
  have bp' : bounded_presentation_embedding D' E (A * p) (s 4) (s 4) := theta_separation_mono (bounded_embedding_comp affine_product_remainder_le bp (bounded_embedding_of_det_bound iA.1 iA.2.2 exists_kernel_vector_detecting_rows)) (by omega) (by omega)
  obtain ⟨q', j₁, bracket_quadratic_form_le, subadditive_iteration_bound_2, hj, eventually_eq_of_equal_invariants, exists_valuation_comparison_family, it⟩ := iterated_directional_deriv E D' (A * p) (s 4) adjoint_intertwining_eq.2.1 affine_product_remainder_le h_loc_15413 bp'
    (h_arg_117.2.2.2.2.1.trans (Int.ofNat_le.2 (by omega)))
  replace subadditive_iteration_bound_2 := subadditive_iteration_bound_2.trans (Q.p 4 5 (by omega))
  have eval_product_coeff_relation : E.n / D'.n = D.n / D'.n := congrArg (· / D'.n) en
  simp only [eval_product_coeff_relation] at exists_valuation_comparison_family it
  generalize D.n / D'.n = e at e0 le exists_valuation_comparison_family it ⊢
  obtain ⟨-, -, -, h_arg_319, h_arg_10362⟩ := odd_box_size_mul_square.pos
  obtain ⟨-, -, -, wei_121, h_arg_14160⟩ := lie_derivation_defects.pos
  obtain ⟨-, -, -, h_le_5032, h_arg_12117⟩ := h_arg_8442.pos
  have m1 := Q.m 5 6 (a := M') (b := 3 * q') (by omega) (by omega)
  have dot_product_singleton_words := Q.m 2 3 (a := e) (b := h_mem_747) (by omega) (by omega)
  have FreeGradedGenerators : 0 < M' * (3 * q') := by positivity
  have y' := h_arg_117.2.2.2.1 _ cut.exists_limit_polynomial_system.2.2.2
  have sz : PolynomialExpressionBound D' t' (3 * q') (s 11) (s 4) fun y => bounded_complex_family (s 23) (j₁ y ^ h_mem_747 • h_le_963 (aeval_eq_zero_iff_of_prime_relation (A * p) y)) := ⟨e * k,
    Q.m 3 4 (by omega) (by omega), _, exists_valuation_comparison_family 3 k v subspace_discrepancy, ⟨_, y', mul_ne_zero (pow_ne_zero _ (eventually_eq_of_equal_invariants _ y')) (by
      rwa [rational_action_mul, ← rational_action_mul p])⟩, fun y o nz => bounded_family_smul (wed_100 _ (by
        rw [rational_action_mul]
        exact (up eigenspace_inf_finrank_bound y h_loc_6950 o).aeval_preserves_congruence iA exists_kernel_vector_detecting_rows (Q.m 12 13 (by omega) (by omega)) (
          calc _ ≤ s 12 * (s 12 * s 12) ^ 2 * s 12 := by gcongr <;> omega
            _ = s 12 ^ 6 := by ring
            _ ≤ _ := Q.p 12 13 (by omega))) (right_ne_zero_of_mul nz)) (pow_ne_zero _ (eventually_eq_of_equal_invariants y o.choose_spec.2.2.1.1))⟩
  obtain ⟨d₁, ρ, h_loc_17742, map_zeta_ratio_inv_action, adjoint_translation_formula⟩ := derivation_residue_set _ (Q.exists_iterate_close_to_constant Q (fun _ => le_rfl) 6 17).exi_145 D' ι' t' (M' * (3 * q')) ⟨h_loc_15413, h_loc_14549,
    theta_separation_mono h_arg_117 (show _ ≤ s 6 by omega) (show _ ≤ s 6 by omega), ex', FreeGradedGenerators, (dvd_mul_right 3 q').mul_left _, m1,
      show _ ≤ s 6 by omega⟩ (e * h_mem_747) w' coordinate_matrix_linear_map_2 r' (fun y => j₁ y ^ h_mem_747 • h_le_963 (aeval_eq_zero_iff_of_prime_relation (A * p) y)) z' M' _ (mul_pos e0 h_arg_319) g'.1
    (show _ ≤ s 6 by omega) (fun i => orthogonal_decomposition_of_dvd (exists_valuation_comparison_family 3 h_mem_747 _ (odd_box_size_mul_square.exists_valuation_comparison_family i)) (dvd_mul_left _ _)) h_arg_8442 (dvd_mul_right _ _)
    (fun f => it 3 h_mem_747 coordinate_matrix_linear_map_2 h_le_963 _ _ w' f odd_box_size_mul_square FreeGradedGenerators) (((sz.projective_point_condition_mono (dvd_mul_left _ M') le_rfl le_rfl fun _ _ => id).eve_100 exists_integral_commutator_expansion
      ((h_arg_8933 11).projective_point_condition_mono (dvd_mul_right _ _) le_rfl le_rfl fun _ _ => id)).projective_point_condition_mono dvd_rfl le_rfl (show _ ≤ s 7 by omega)
        fun y _ h => ⟨h.1, coordinate_bound_mono_1 h.2 (Nat.cast_le.2 (show s 21 ≤ s 23 by omega))⟩)
  change BoundedAlgebraicInteger (s 24) d₁ at map_zeta_ratio_inv_action
  simp only [smul_smul] at adjoint_translation_formula
  obtain ⟨skew_adjoint_of_hermitian_contraction, h_arg_13536, h_arg_11086, dA⟩ := is_adjoint_weight_basis.Int_101.inverse_height_bound iA.1 exists_kernel_vector_detecting_rows iA.2.2
  replace h_arg_11086 := h_arg_11086.trans (Q.m 4 5 (by omega) (by omega))
  obtain ⟨ρ', h_loc_24581⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w) h_arg_319
  obtain ⟨c', -⟩ := matrix_reduction_of_auxiliary_bounds D'
  obtain ⟨block_matrix_complexity_bound, -⟩ := matrix_reduction_of_auxiliary_bounds E
  refine ⟨h_mem_747, h_arg_319, by omega, fun N s' Q' is_compatible_lie_extension l1 exists_square_decomposition_of_quartic => ?_⟩
  have exists_symplectic_action_with_shift : 0 < q * N * skew_adjoint_of_hermitian_contraction := by positivity
  obtain ⟨ν, h_loc_2383, h_loc_13148, co⟩ := bounded_relation_complexity_of_section_coordinate D E r coordinate_matrix_linear_map_2 M 3 w h_mem_747 z h_le_963 _ _ exists_symplectic_action_with_shift lie_derivation_defects odd_box_size_mul_square g.2.1 h_arg_9901
  obtain ⟨d₂, h_loc_1718, determinant_product_equations_of_fintype, T1⟩ := hk D E r coordinate_matrix_linear_map_2 M 3 w h_mem_747 z h_le_963 (s 2) β h_arg_6894 lam lE (s 18) _ ν exi_145 (by omega) (by omega)
    (self_pairing_eq_one_of_not_isomorphic.trans (Int.ofNat_le.2 (by omega))) (exists_kernel_vector_detecting_rows.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) exists_symplectic_action_with_shift h_loc_2383 lie_derivation_defects odd_box_size_mul_square
    (compatible_lie_embedding_mono analytic_line_restriction (Q.p 2 5 (by omega)) le_rfl) (compatible_lie_embedding_mono LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.matrix_evaluations_eq_on_domain 0 1
  have := Q'.matrix_evaluations_eq_on_domain 1 2
  have := Q'.matrix_evaluations_eq_on_domain 2 3
  have := Q'.matrix_evaluations_eq_on_domain 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * skew_adjoint_of_hermitian_contraction : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have shifted_commutator_sandwich_eq_zero := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le self_pairing_eq_one_of_not_isomorphic)
    have mul_106 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le exists_kernel_vector_detecting_rows)
    generalize (scaled_mul_mem_filtration D.L ℤ).det.natAbs = a at h_loc_13148 shifted_commutator_sandwich_eq_zero
    generalize (scaled_mul_mem_filtration E.L ℤ).det.natAbs = b at h_loc_13148 mul_106
    have evr_100 := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have blm_100 := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have def_100 := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have eta_100 := derivation_bound_of_gauss_valuation (b := a * b * (M * 3)) (e := D.n ^ 2) is_compatible_lie_extension q0 h_arg_13536 h_loc_2383 (h_loc_13148.trans_eq (by simp only [mul_assoc])) exists_square_decomposition_of_quartic
    generalize a * b * (M * 3) = c at blm_100 eta_100
    generalize D.n ^ 2 = f at def_100 eta_100
    have par_102 := Q'.m 1 2 (a := 2 * (q + s' 0 + skew_adjoint_of_hermitian_contraction) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + skew_adjoint_of_hermitian_contraction) + c) * f = u at par_102 eta_100
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 exists_symplectic_action_with_shift) (Nat.one_le_cast.2 h_loc_2383))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl eta_100) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 2 3 (a := s 2 + s 18 + (q + s' 0 + skew_adjoint_of_hermitian_contraction + u) + 2) (by omega))
  have exi_119 : (s 24 : ℝ) ≤ s' 3 := Nat.cast_le.2 (by omega)
  replace map_zeta_ratio_inv_action := W.IntegralLinearIndependence.mono map_zeta_ratio_inv_action exi_119
  replace determinant_product_equations_of_fintype := W.IntegralLinearIndependence.mono determinant_product_equations_of_fintype lb
  have h_le_5680 : ((w' + e * h_mem_747 : ℕ) : ℝ) * s' 3 + (h_mem_747 + w : ℕ) * s' 3 ≤ s' 5 := by
    have evr_100 := Q'.m 3 4 (a := w' + e * h_mem_747) (b := s' 3) (by omega) (by omega)
    have blm_100 := Q'.m 3 4 (a := h_mem_747 + w) (b := s' 3) (by omega) (by omega)
    exact_mod_cast (add_le_add evr_100 blm_100).trans (by omega)
  refine ⟨_, mul_ne_zero (pow_ne_zero _ h_loc_1718) (pow_ne_zero _ h_loc_17742), W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.mul (W.IntegralLinearIndependence.pow determinant_product_equations_of_fintype _) (W.IntegralLinearIndependence.pow map_zeta_ratio_inv_action _)) h_le_5680,
    fun η h_loc_3930 integral_instance => ?_⟩
  have i' := ordered_family_iso_mul h_loc_3930 (is_adjoint_weight_basis.Int_101.ordered_family_iso_inv iA.1)
  have d' := den_mul_entry_dvd (mul_pos q0 is_compatible_lie_extension) h_arg_13536 integral_instance dA
  obtain ⟨j, hj', T1⟩ := T1 _ i' d' (co _ i' d').1 (co _ i' d').2
  have AdjointGeneratingTriple := lie_factor_isomorphism_smul (σ := fun y => ρ' * j₁ y ^ w) (τ := fun y => ρ * j₁ y ^ h_mem_747) (show LieFactorIsomorphism D'.X _ d₂ h_mem_747 w
    (fun y => j (aeval_eq_zero_iff_of_prime_relation (A * p) y) • z (aeval_eq_zero_iff_of_prime_relation (η * A⁻¹) (aeval_eq_zero_iff_of_prime_relation (A * p) y))) fun y => h_le_963 (aeval_eq_zero_iff_of_prime_relation (A * p) y) from
      ⟨fun i => bounded_arithmetic_theta_comp (T1.1 i) bp'.2.2.2.1, fun i => bounded_arithmetic_theta_comp (T1.2 i) bp'.2.2.2.1⟩) fun y => by
    rw [mul_pow, mul_pow, h_loc_24581, ← pow_mul, ← pow_mul, mul_comm w]
  have e1 : ∀ y, aeval_eq_zero_iff_of_prime_relation (η * A⁻¹) (aeval_eq_zero_iff_of_prime_relation (A * p) y) = aeval_eq_zero_iff_of_prime_relation (η * p) y := fun y => by
    rw [← rational_action_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (Z.Ari_100.is_unit_det_of_ordered_family_iso iA.1)]
  simp only [smul_smul, e1] at AdjointGeneratingTriple
  rw [show h_mem_747 * (e * w) = w * (e * h_mem_747) by ring]
  exact ⟨_, (period_comparison_family D').mul_mem ((period_comparison_family D').smul_mem ((period_comparison_family D').pow_mem hj w) ρ') (pullback_of_ad_intertwining L.lie_norm_bound L.lie_matrix_norm_bound c' block_matrix_complexity_bound
    (L.hom_intertwines_ad ⟨bp'.2.2.1, bp'.2.2.2.1⟩) bp'.2.2.2.1 hj'),
    lie_factor_isomorphism_mono (lie_factor_power_bound (lie_factor_isomorphism_mono AdjointGeneratingTriple lb) (lie_factor_isomorphism_mono adjoint_translation_formula exi_119) determinant_product_equations_of_fintype map_zeta_ratio_inv_action h_arg_319 wei_121 h_le_5032 (mul_pos e0 h_arg_319)) h_le_5680⟩
theorem uniform_weight_cutout_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (exists_integral_commutator_expansion : unit_valuation_locus_realization) (bounded_complexity_polynomial_locus : polynomial_differentiation_condition_1.theta_relation_condition_2 S) (bounded_relation_complexity_of_section_coordinate : theta_valuation_condition S) (cut : CutOutInWeight_1 D₀ y₀ t₀) (ln : n ≤ valuation_filtration_piece) (d₀ : D₀.n ≤ n)
    (zp : ∃ c ≤ valuation_filtration_piece, matrix_family D₀ y₀ t₀ n c w₀) (em : ∃ c ≤ valuation_filtration_piece, matrix_entry_bound_1 D₀ y₀ t₀ n w₀ c) (matrix_transform_bound_mono_1 : ∃ c ≤ valuation_filtration_piece, bounded_matrix_family D₀ y₀ t₀ n c)
    (measure_estimate_of_continuous_graph : ∃ c ≤ valuation_filtration_piece, matrix_index_set D₀ y₀ t₀ n c) (la : ∃ c ≤ valuation_filtration_piece, matrix_finset n c) (ch : ∃ c ≤ valuation_filtration_piece, finite_index_family n c) (hk : ∃ c ≤ valuation_filtration_piece, augmented_witt_lift_evaluation_condition n c)
    (re : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.number_field_polynomial_bound.matrix_index_family n c) (fa : ∃ c ≤ valuation_filtration_piece, finite_matrix_family n c) (iterated_directional_deriv : ∃ c ≤ valuation_filtration_piece, matrix_support n c) : PolynomialMethods.number_field_polynomial_bound.period_function_space_2 S D₀ n (PolynomialMethods.A 99 valuation_filtration_piece) := by
  classical
  replace zp := exists_reduced_matrix_witness zp
  have nonpos_of_binary_coordinates : SmallParameterValuation t₀ n w₀ := zp.imp fun _ h => h.2
  replace matrix_transform_bound_mono_1 := exists_bounded_matrix_family_1 definable_vector_combination exists_integral_commutator_expansion ln matrix_transform_bound_mono_1
  replace em := exists_small_parameter_witness em nonpos_of_binary_coordinates
  have eva_110 := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 10) (exists_bounded_specialized_family (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) exists_integral_commutator_expansion (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition zp) matrix_transform_bound_mono_1)
  have derivation_residue_set := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 15) (combine_specialized_matrix_bounds (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) exists_integral_commutator_expansion (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition re) nonpos_of_binary_coordinates (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition em) eva_110)
  obtain ⟨BoundedProjectionData, xs, matrix_transform_bound_mono_1⟩ := matrix_transform_bound_mono_1
  obtain ⟨C₀, x₀, separating_coordinates_smul, g_of_lefschetz_and_symmetric_operators⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 20) (matrix_witness_bound_of_coefficients (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) exists_integral_commutator_expansion bounded_complexity_polynomial_locus cut.exists_limit_polynomial_system.2.1 (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition zp) (PolynomialMethods.NumberFieldPolynomials_5.up xs) matrix_transform_bound_mono_1 (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition em) derivation_residue_set
    (PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (exists_uniform_matrix_witness (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) exists_integral_commutator_expansion (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition la) eva_110)))
  obtain ⟨C₁, x₁, h_loc_8311, valuation_specialization_of_integral_generator⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 25) (filtration_bound_of_matrix_reduction (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) matrix_reduction_of_auxiliary_bounds exists_integral_commutator_expansion bounded_relation_complexity_of_section_coordinate (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition hk) (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition measure_estimate_of_continuous_graph) (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition iterated_directional_deriv) cut (PolynomialMethods.NumberFieldPolynomials_5.affine_lie_morphism_of_torsion_fixed derivation_residue_set) x₀ g_of_lefschetz_and_symmetric_operators)
  obtain ⟨c₁, x₂, ch⟩ := ch
  obtain ⟨c₂, x₃, fa⟩ := fa
  choose r z hz using exists_independent_subfamily_span_eq cut g_of_lefschetz_and_symmetric_operators
  obtain ⟨c, definable_exists_of_reindexing, hc⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 99) (column_factorization_growth_bound (C := C₁ + c₁ + c₂ + n) (PolynomialMethods.NumberFieldPolynomials_5.exi_138 (j := 30) definable_vector_combination) (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ln) 31)
  refine ⟨c, definable_exists_of_reindexing, r, z, fun D ι X M h_loc_14320 exi_145 h_arg_3978 M0 lie_word_functional_list exists_uniform_length_of_degree_growth => ?_, fun Q₀ => ?_⟩
  swap
  · obtain ⟨ι₀, t, w, a, g⟩ := hz D₀ 3 1 _ cut.exists_limit_polynomial_system.1 d₀ identity_presentation_embedding three_pos dvd_rfl le_add_self
    have q := column_factorization_ideal_bounds (C := C₁ + c₁ + c₂ + n) (Y := PolynomialMethods.number_field_polynomial_bound.mul_ad_eq_zero_of_weights D₀ + 3 + n + Q₀)
    have l := hc (PolynomialMethods.number_field_polynomial_bound.mul_ad_eq_zero_of_weights D₀ + 3) Q₀ Q₀.cast_nonneg
    rw [Nat.ceil_natCast] at l
    replace l : exists_column_submatrix_factorization (C₁ + c₁ + c₂ + n) (PolynomialMethods.number_field_polynomial_bound.mul_ad_eq_zero_of_weights D₀ + 3 + n + Q₀) 31 ≤ (PolynomialMethods.number_field_polynomial_bound.mul_ad_eq_zero_of_weights D₀ + Q₀ + 5) ^ c := Nat.cast_le.1 (l.trans_eq (by push_cast; ring))
    have s0 : exists_column_submatrix_factorization (C₁ + c₁ + c₂ + n) (PolynomialMethods.number_field_polynomial_bound.mul_ad_eq_zero_of_weights D₀ + 3 + n + Q₀) 0 = PolynomialMethods.number_field_polynomial_bound.mul_ad_eq_zero_of_weights D₀ + 3 + n + Q₀ := rfl
    generalize exists_column_submatrix_factorization (C₁ + c₁ + c₂ + n) (PolynomialMethods.number_field_polynomial_bound.mul_ad_eq_zero_of_weights D₀ + 3 + n + Q₀) = s at q l s0
    have := q.matrix_evaluations_eq_on_domain 0 2
    have := q.matrix_evaluations_eq_on_domain 4 14
    have := q.matrix_evaluations_eq_on_domain 14 31
    obtain ⟨k, transcendence_basis_specialization_step, v, f, nz, p⟩ := (g.2.2 s q.exi_145 (le_self_add.trans s0.ge)).2.2 4
    obtain ⟨Ξ, h1, h2⟩ := matrix_transform_bound_mono_1 _ (q.valuation_of_directional_difference 2).exi_145 D₀ ι₀ t 3 (a.mono ((le_self_add.trans s0.ge).trans (show s 0 ≤ s 2 by omega)))
      (fun y => W.GermExpressionBound D₀ (s 4) y ∧ bounded_complex_family (s 14) (z D₀ 3 y)) ⟨k, transcendence_basis_specialization_step, v, f, nz, fun y o n => ⟨o.choose_spec.2.2, p y o n⟩⟩
    exact ⟨Ξ, coordinate_bound_antitone h1 (show Q₀ ≤ s 2 by omega), fun y m => ⟨is_adjoint_weight_basis.Int_101.germ_bound_of_dvd (h2 y m).2.1 (by omega),
      coordinate_bound_mono_1 (h2 y m).2.2 (Nat.cast_le.2 (by omega))⟩⟩
  clear xs x₀ x₁ x₂ x₃ definable_exists_of_reindexing ln
  obtain ⟨s, Q, s0, exi_138⟩ : ∃ s, IteratedIdealBounds (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', IteratedIdealBounds (C₁ + c₁ + c₂ + n) s' ∧
      s 24 ≤ s' 0 ∧ L ≤ s' 0 ∧ (s' 7 : ℝ) ≤ (X + L + 2) ^ c := ⟨exists_column_submatrix_factorization _ (X + n), column_factorization_ideal_bounds, rfl, fun L l =>
    ⟨_, (column_factorization_ideal_bounds (Y := X + n + ⌈L⌉₊)).valuation_of_directional_difference 24, column_factorization_ideal_bounds.finrank_le_sum_local_contributions le_self_add 24, (Nat.le_ceil L).trans (Nat.cast_le.2
      (le_trans (show _ ≤ 6 * (X + n + ⌈L⌉₊) + 2 by omega) (column_factorization_ideal_bounds.matrix_evaluations_eq_on_domain 0 24))), hc X L l⟩⟩
  have := Q.matrix_evaluations_eq_on_domain 0 1
  have := Q.matrix_evaluations_eq_on_domain 1 2
  have := Q.matrix_evaluations_eq_on_domain 2 3
  have := Q.matrix_evaluations_eq_on_domain 3 4
  have := Q.matrix_evaluations_eq_on_domain 4 11
  have := Q.matrix_evaluations_eq_on_domain 11 17
  have := Q.matrix_evaluations_eq_on_domain 17 24
  have nat : s 24 ≤ (X + 2) ^ c := by
    obtain ⟨s', Q', l1, -, exi_119⟩ := exi_138 0 le_rfl
    have := Q'.matrix_evaluations_eq_on_domain 0 7
    rw [add_zero] at exi_119
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast exi_119)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X h_loc_14320 exi_145 h_arg_3978 M0 lie_word_functional_list exists_uniform_length_of_degree_growth
  rw [s0] at a g
  obtain ⟨lie_derivation_defects, ⟨β, lam, analytic_line_restriction⟩, -⟩ := g.2.2 s Q.exi_145 le_rfl
  refine ⟨⟨w, tagged_preservation_mono lie_derivation_defects (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' h_loc_15413 h_arg_117 h_lt_644 h_arg_3244 h_le_7753 => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) exi_145 (by omega) lie_derivation_defects β lam (s 17) (Nat.cast_nonneg _)
      (compatible_lie_embedding_mono analytic_line_restriction (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have analytic_at_of_local_condition : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, exists_square_decomposition_of_quartic, exi_119⟩ := exi_138 _ analytic_at_of_local_condition
    exact ⟨σ, 𝔇, β, h, analytic_local_section_mono h1 (((pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl exists_square_decomposition_of_quartic) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 0 7 (a := s 1 + s 17 + s' 0 + 2) (by omega))).trans exi_119), h2⟩
  by_cases exists_continuous_polynomial_divided_difference : D'.n ≤ D.n
  swap
  · exact ⟨1, 1, one_pos, one_pos, by omega, fun N _ => ⟨1, one_ne_zero, W.IntegralLinearIndependence.mono W.IntegralLinearIndependence.tendsto_of_flat_valuation_transfer (by
      have := Real.log_natCast_nonneg N; positivity), fun α b _ => (exists_continuous_polynomial_divided_difference (b.2.1.symm.trans_le α.rank_le_height)).elim⟩⟩
  obtain ⟨ι₁, t', w', a', g'⟩ := hz D' M' ι' X h_loc_15413 (exists_continuous_polynomial_divided_difference.trans exi_145) h_arg_117 h_lt_644 h_arg_3244 h_le_7753
  rw [s0] at a' g'
  obtain ⟨-, -, -, tez_100, lw⟩ := lie_derivation_defects.pos
  obtain ⟨-, -, -, h_loc_14471, lw'⟩ := (g'.2.2 s Q.exi_145 le_rfl).1.pos
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X exi_145 h_loc_14320 h_loc_15413 h_arg_117.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos exists_continuous_polynomial_divided_difference (Nat.pos_of_ne_zero fun z => h_loc_15413.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have lie_compatible_arithmetic_action := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => valuation_specialization_of_integral_generator s Q.exi_145 D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
    (f2 p hp).2.1 (theta_separation_mono (f2 p hp).2.2.1 le_rfl (Q.p 0 1 (by omega))) (fun eigenspace_inf_finrank_bound y x ⟨l', evr_100, blm_100, def_100⟩ =>
      power_series_evaluation_condition.mono ((f2 p hp).2.2.2.1 t' eigenspace_inf_finrank_bound _ l' y x evr_100 blm_100 def_100) lie_compatible_arithmetic_action) q0 (lq.trans (Q.p 0 1 (by omega)))
  generalize D.n / D'.n = e at e0 le hm
  have p0 := Finset.prod_pos m0
  have lp := (Finset.prod_le_pow_card 𝓓 m _ lm).trans (Q.p 2 3 (by omega))
  have exists_monic_division_degree_bound := fun p => Finset.dvd_prod_of_mem m (s := 𝓓) (a := p)
  generalize ∏ p ∈ 𝓓, m p = μ at p0 lp exists_monic_division_degree_bound
  have evr_100 := Q.m 1 2 (a := e) (b := w) (by omega) (by omega)
  have blm_100 := add_le_add (Q.m 3 4 (a := μ) (b := w') (by omega) (by omega)) (Q.m 3 4 (a := μ) (b := e * w) (by omega) (by omega))
  refine ⟨_, _, mul_pos p0 h_loc_14471, mul_pos p0 (mul_pos e0 tez_100), blm_100.trans (by omega), fun N is_compatible_lie_extension => ?_⟩
  obtain ⟨s', Q', l1, exists_square_decomposition_of_quartic, exi_119⟩ := exi_138 _ (Real.log_natCast_nonneg N)
  choose! d d0 derivation_eq_on_transcendence_basis hd using fun p hp => hm p hp N s' Q'.exi_145 is_compatible_lie_extension l1 exists_square_decomposition_of_quartic
  have := Q'.matrix_evaluations_eq_on_domain 0 5
  have := Q'.matrix_evaluations_eq_on_domain 5 6
  have hT : ∀ T ⊆ 𝓓, BoundedAlgebraicInteger (s' 6 - s' 5) (∏ p ∈ T, d p) := fun T i => W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.witt_filtration_finset_prod T d _ fun p m => derivation_eq_on_transcendence_basis p (i m)) (by
    have := Finset.card_le_card i
    rw [Finset.sum_const, nsmul_eq_mul, le_sub_iff_add_le, ← add_one_mul]
    exact_mod_cast Q'.m 5 6 (a := T.card + 1) (by omega) (by omega))
  have zp := W.IntegralLinearIndependence.mono (hT _ subset_rfl) (sub_le_self _ (Nat.cast_nonneg _))
  have exists_affine_fourth_power_repr : (μ : ℝ) * s' 6 ≤ _ := le_trans (by exact_mod_cast Q'.m 6 7 (a := μ) (by omega) (by omega)) exi_119
  refine ⟨_, pow_ne_zero μ (Finset.prod_ne_zero_iff.2 d0), W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.pow zp μ) exists_affine_fourth_power_repr, fun α b dα => ?_⟩
  obtain ⟨p, hp, η, h_loc_3930, rfl, integral_instance⟩ := f1 α N b dα
  obtain ⟨k, rfl⟩ := exists_monic_division_degree_bound p hp
  refine (hd p hp η h_loc_3930 integral_instance).imp fun j T => ⟨T.1, ?_⟩
  have T1 := lie_factor_comp_bound T.2 (hT _ (𝓓.erase_subset p)) (add_sub_cancel _ _).le
  rw [Finset.prod_erase_mul _ _ hp] at T1
  have transcendence_basis_specialization_step := Nat.le_mul_of_pos_left k (m0 p hp)
  have adjoint_translation_formula := lie_factor_comp_bound (lie_factor_iso_scale T1 (Nat.pos_of_mul_pos_left p0)) (W.IntegralLinearIndependence.pow zp (m p * k - k))
    (le_of_eq_of_le (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le transcendence_basis_specialization_step]) exists_affine_fourth_power_repr)
  rwa [← pow_add, Nat.sub_add_cancel transcendence_basis_specialization_step, mul_right_comm (m p) w', mul_right_comm (m p) (e * w)] at adjoint_translation_formula
end finite_scale_index.polynomial_differential_condition_15.T
