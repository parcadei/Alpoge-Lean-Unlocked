import P.IntermediateFieldOfPolynomialHypothese_M66530
import P.RelationWitnessCompatible_M79764
import P.TrdegOfIndependentCoordinatePolynomial_M99235
import P.ExistsChartForParameterFiber_M99017
import P.MatrixConditionOfTrace_M03261
import P.ExistsMatrixEntryBoundOfTraceLe_M22545

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.T
open Matrix Complex SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties SiegelGeometry.finite_place_chordal_distance_properties.T IntermediateField
open W (BoundedAlgebraicInteger bounded_complex_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
variable {g m N : ℕ} {τ τ' : WittCoordinateLift g} {V : Fin m → upper_half_plane_relation g ℤ}
theorem reduced_period_matrix_mem {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {c : ℝ} (hc : 0 < c) (directional_data_of_sequence : g ≤ valuation_filtration_piece) (nat_matrix_to_real : c⁻¹ ≤ valuation_filtration_piece) : ∃ C ≤ PolynomialMethods.A 3 valuation_filtration_piece, ∀ (τ : WittCoordinateLift g) (A : upper_half_plane_relation g ℤ) (N : ℕ), Med_100 c τ → exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ → eval_ratio_field_descent A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', β, hc', determinant_product_equations_of_pos⟩ := polynomial_matrix_criterion_2 g c hc valuation_filtration_piece definable_vector_combination directional_data_of_sequence nat_matrix_to_real
  obtain ⟨C, β', det_102⟩ := polynomial_specialization_condition_holds_6 (power_series_order_ideal g) c' hc' _ (PolynomialMatrix_4.ContainsSpecialLinear_1.E definable_vector_combination 2) (PolynomialMatrix_4.up (PolynomialMatrix_4.card_order_ideal_le definable_vector_combination directional_data_of_sequence)) β
  refine ⟨⌈C⌉₊, PolynomialMethods.PolynomialGrowth.lie_preservation_equations definable_vector_combination ((Nat.ceil_le.2 β').trans_eq (PolynomialMatrix_4.exp_iterate_add 5 2 valuation_filtration_piece)), fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := (coefficient_norm_estimate g).1 τ r.1
  replace derivation_coordinate_eq_sum : _ = _ := derivation_coordinate_eq_sum
  have ad_intertwine_mul_vec : real_matrix_of_int (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have sec_103 := J_squared (Fin g) ℝ
  have ad : ∀ A : upper_half_plane_relation g ℤ, real_matrix_of_int (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (real_matrix_of_int A)ᵀ * J _ ℝ) := fun A => by
    rw [← ad_intertwine_mul_vec, show (real_matrix_of_int A)ᵀ = real_matrix_of_int Aᵀ from rfl, ← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3]
    exact Matrix.map_neg _ (by simp) _
  have shifted_commutator_sandwich_eq_zero : ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ → exists_derivation_over_algebraic_extension (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ exists_matrix_of_integral_pairing τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [to_real_of_int, transpose_mul, transpose_mul] at this
    change _ = _
    rw [to_real_of_int, ad]
    have h_loc_22924 : J (Fin g) ℝ * (complex_of_rooted_direction_system τ)ᵀ + complex_of_rooted_direction_system τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (complex_of_rooted_direction_system τ)ᵀ * sec_103 + sec_103 * complex_of_rooted_direction_system τ * J (Fin g) ℝ -
        J (Fin g) ℝ * derivation_coordinate_eq_sum * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (real_matrix_of_int A)ᵀ * derivation_coordinate_eq_sum - h_loc_22924 * (real_matrix_of_int A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have mul_106 : ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ → (finite_type_of_open_fiber_point τ)⁻¹ * (real_matrix_of_int A)ᵀ * finite_type_of_open_fiber_point τ = real_matrix_of_int (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := shifted_commutator_sandwich_eq_zero A h
    rw [to_real_of_int] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (real_matrix_of_int (-_)) deriv_eq_sub_base_value.det_pos.ne'.isUnit, finite_type_of_open_fiber_point, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -sec_103 * (real_matrix_of_int A)ᵀ * J (Fin g) ℝ * complex_of_rooted_direction_system τ
  refine (det_102 _ _ (N + 1) {A | exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ ∧ eval_ratio_field_descent A ≤ N} (determinant_product_equations_of_pos τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨shifted_commutator_sandwich_eq_zero A a1, le_of_eq_of_le ?_ a2⟩, (mul_106 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_106 A hA.1, ← real_matrix_of_int_mul_3, ← to_real_of_int, T.trace_to_real_1, trace_extension, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [eval_ratio_field_descent, eval_ratio_field_descent, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem witt_lift_valuation_estimate {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (base : SiegelGeometry.absolute_value_hypothesis) (determinant_bounds_of_local_subgroups : finite_matrix_condition_3) {c : ℝ} (hc : 0 < c) (directional_data_of_sequence : g ≤ valuation_filtration_piece) (nat_matrix_to_real : c⁻¹ ≤ valuation_filtration_piece) : ∃ κ ≤ PolynomialMethods.A 12 valuation_filtration_piece, ∀ (τ : WittCoordinateLift g) m (V : Fin m → upper_half_plane_relation g ℤ) (N : ℕ), Med_100 c τ →
    (∀ k, exists_derivation_over_algebraic_extension (V k) ∈ exists_matrix_of_integral_pairing τ ∧ eval_ratio_field_descent (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    complex_of_rooted_direction_system τ ∈ Submodule.span ℝ (Set.range fun k => real_matrix_of_int (V k)) → ∃ N', BoundedCoefficientFamily τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, h_le_6287, en⟩ := reduced_period_matrix_mem definable_vector_combination hc directional_data_of_sequence nat_matrix_to_real
  obtain ⟨b, h_le_977, Z⟩ := MatrixSubmoduleGeometry.Z.matrix_condition_of_maximal_difference MatrixSubmoduleGeometry.intertwine_and_conjugate_hom (power_series_order_ideal g) _ (PolynomialMatrix_4.ContainsSpecialLinear_1.E definable_vector_combination 1) (PolynomialMatrix_4.card_order_ideal_le definable_vector_combination directional_data_of_sequence)
  replace h_le_977 := PolynomialMethods.PolynomialGrowth.lie_preservation_equations definable_vector_combination (h_le_977.trans_eq (PolynomialMatrix_4.exp_iterate_add 2 1 valuation_filtration_piece))
  obtain ⟨κ, h_le_4920, H⟩ := determinant_bounds_of_local_subgroups g c hc valuation_filtration_piece definable_vector_combination directional_data_of_sequence nat_matrix_to_real
  replace h_le_4920 := PolynomialMethods.PolynomialGrowth.lie_preservation_equations definable_vector_combination h_le_4920
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun τ m V N r h1 h2 h3 => ?_⟩
  clear h_le_6287 h_le_977 h_le_4920
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (exponential_coordinate_list_holds g).2.1
  have ad : SmallRangeSequence (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (derivation_residue_inf exponential_coordinate_list_holds _ _).ge ⟨a2, (s2 _).2 ((coefficient_norm_estimate g).1 τ r.1).2.1⟩⟩
  have is_compatible_lie_extension : (0 : ℝ) ≤ N := N.cast_nonneg
  have deformed_anticommutator : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans deformed_anticommutator
  have t2 : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔰) ((N + 2) ^ b) := by
    convert (Z N is_compatible_lie_extension).2.1 _ (finite_bound_of_coefficient_norm coefficient_norm_estimate base (is_term_conditional_prod coefficient_norm_estimate) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * exists_derivation_over_algebraic_extension _ + exists_derivation_over_algebraic_extension _ * A = 0
    rw [← zero_sub, matrix_extension_sub, T.map_symplectic_form_rat_1, show exists_derivation_over_algebraic_extension (0 : upper_half_plane_relation g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PlaceSpecialization]
  obtain ⟨N', evr_100, blm_100⟩ := (H _ τ ((polynomial_continuity_holds g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((map_pow_and_aeval_of_map_mul_right C 1 deformed_anticommutator).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, evr_100⟩,
    blm_100.trans (T.up deformed_anticommutator (by positivity) (T.up deformed_anticommutator (by positivity) le_rfl b) κ)⟩
theorem growth_field_condition_of_matrix_groups (base : SiegelGeometry.absolute_value_hypothesis) (g1 : unlikely_intersection_height_bound_2) (determinant_bounds_of_local_subgroups : finite_matrix_condition_3) : PolynomialMethods.PolynomialGrowth.bounded_degree_field_for_theta_frame := fun g M c₁ g_of_lefschetz_and_symmetric_operators ht => by
  have definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 c₁ := g_of_lefschetz_and_symmetric_operators.exi_138
  have hM := g_of_lefschetz_and_symmetric_operators.localized_indicator_weight_sub_eq
  have directional_data_of_sequence := g_of_lefschetz_and_symmetric_operators.standard_growth_le
  have hc : (0 : ℝ) < 1 / SiegelGeometry.N.dist_le_of_rare_residue_error g := one_div_pos.2 (by exact_mod_cast SiegelGeometry.N.residue_error_bound_pos g)
  have nat_matrix_to_real : (1 / SiegelGeometry.N.dist_le_of_rare_residue_error g : ℝ)⁻¹ ≤ c₁ := by rw [one_div, inv_inv]; exact_mod_cast g_of_lefschetz_and_symmetric_operators.red.2.2
  have pow_100 : ∀ σ ∈ exi_130 g, ∃ γ : SiegelGeometry.GermExpressionBound g, Med_100 (1 / SiegelGeometry.N.dist_le_of_rare_residue_error g) (SiegelGeometry.arithmeticAction_1 γ.1 σ) := fun σ h => (g_of_lefschetz_and_symmetric_operators.red.1 σ h).imp fun _ => g_of_lefschetz_and_symmetric_operators.red.2.1 _
  have b := g_of_lefschetz_and_symmetric_operators.base
  generalize (1 / SiegelGeometry.N.dist_le_of_rare_residue_error g : ℝ) = c at hc nat_matrix_to_real pow_100 b
  obtain ⟨M₂, dot_product_singleton_words, g1⟩ := g1 g
  obtain ⟨C, h_le_6287, en⟩ := reduced_period_matrix_mem definable_vector_combination hc directional_data_of_sequence nat_matrix_to_real
  obtain ⟨κ, h_le_977, cs⟩ := witt_lift_valuation_estimate definable_vector_combination base determinant_bounds_of_local_subgroups hc directional_data_of_sequence nat_matrix_to_real
  obtain ⟨C', h_le_4920, integral_base_of_positive_level⟩ := modular_condition_of_indicator_product nondegenerate_matrix_conditions_hold (finite_bound_of_coefficient_norm coefficient_norm_estimate base (is_term_conditional_prod coefficient_norm_estimate)) (MatrixSubmoduleGeometry.coordinate_reduction_hom MatrixSubmoduleGeometry.exists_box_divisor_of_rational_span) g M c _ b hM c₁ definable_vector_combination g_of_lefschetz_and_symmetric_operators.le.1 g_of_lefschetz_and_symmetric_operators.le.2
  replace h_le_4920 := PolynomialMethods.PolynomialGrowth.lie_preservation_equations definable_vector_combination h_le_4920
  have sum_imaginary_smul_eq : IsIntegral ℚ _ := ((exponential_is_primitive_root hM).isIntegral (by positivity)).tower_top
  have h_le_8825 : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ PolynomialMethods.A 3 c₁ := by
    have := g_of_lefschetz_and_symmetric_operators.le.1
    rw [adjoin.finrank sum_imaginary_smul_eq, ← Polynomial.cyclotomic_eq_minpoly_rat (exponential_is_primitive_root hM) (by positivity), Polynomial.natDegree_cyclotomic]
    exact (Nat.totient_le _).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  have h_le_4047 : c₁ ≤ c₁ := le_rfl
  have h_le_2691 : (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ ≤ PolynomialMethods.A 30 c₁ := by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  have h_le_8009 : ∀ N, Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * (C' * ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4) ≤ (N + 2) ^ PolynomialMethods.A 30 c₁ :=
    fun N => by repeat' first | exact PolynomialMethods.PolynomialGrowth.le_add_two_pow definable_vector_combination | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_›) | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.up ‹_›) | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.PolynomialGrowth.skew_adjoint_of_hermitian_contraction definable_vector_combination | apply PolynomialMethods.PolynomialGrowth.map_mod_principal definable_vector_combination | apply PolynomialMethods.PolynomialGrowth.matrix_condition_quadratic_update definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination
  clear h_le_6287 h_le_977 h_le_4920 h_le_8825 h_le_4047 directional_data_of_sequence nat_matrix_to_real
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  refine ⟨_, le_rfl, fun τ N ⟨hτ, U, hU, hs⟩ => ?_⟩
  generalize PolynomialMethods.A 30 c₁ = ω at h_le_2691 h_le_8009
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : upper_half_plane_relation g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : upper_half_plane_relation g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : upper_half_plane_relation g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : ModularBranchData N τ V := ⟨hτ, fun k => ⟨show _ = _ from to_real_of_int (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [to_real_of_int]
      exact (real_matrix_of_int_mul_3 _ _).symm.trans ((congrArg real_matrix_of_int (hA k).symm).trans (real_matrix_of_int_mul_3 _ _))) _ hs).eq⟩
  have valuation_nat_eq_one_of_comap_eq : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.count_1 (ι := Fin m × power_series_order_ideal g × power_series_order_ideal g) (C * (N + 1))
    (fun d (σ : WittCoordinateLift g) => ModularBranchData N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.paired_splitting_comparison hp
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero, mul_106⟩ := integral_base_of_positive_level τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ dot_product_singleton_words dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := pow_100 τ' mk.tgt
    obtain ⟨u', -, exists_uniform_adjoint_residual_bound⟩ := (number_field_prime_condition_16.differential_property_of_coeff_norm coefficient_norm_estimate g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.trdeg_of_independent_coordinate_polynomials mk.tgt exists_uniform_adjoint_residual_bound (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.matrix_relation_of_modular_compatibility (number_field_prime_condition_16.differential_property_of_coeff_norm coefficient_norm_estimate) mk
    obtain ⟨V'', p''⟩ := p'.trdeg_of_independent_coordinate_polynomials r.1 (fun n _ => (symplectic_congruences γ n).1) (fun n _ => ⟨1, (symplectic_congruences γ n).2.1⟩) fun φ h =>
      ⟨_, exists_alg_equiv_of_fixed_values γ mk.tgt h, fun n _ => (symplectic_congruences γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := pow_100 τ hτ
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨exists_alg_equiv_of_fixed_values γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [descent_eq_neg_trace, descent_eq_neg_trace, exists_ring_hom_extension_of_integral_injective fun n _ => congruent_at_prime_intertwine (symplectic_congruences γ n).2.1 (symplectic_congruences γ n).1 ((symplectic_congruences γ n).2.2 _) ((symplectic_congruences γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.inverse_product_iterate_bound γ * V l - V l * T.inverse_product_iterate_bound γ * V k + valuation_nat_eq_one_of_comap_eq k l) * γ⁻¹.1) (by
      rw [T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (real_matrix_of_int γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (real_matrix_of_int γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (real_matrix_of_int_mul_3 _ _).trans (congrArg (· * _) (real_matrix_of_int_mul_3 _ _))⟩)
  replace n1 := (level_subgroup_of_matrix_and_polynomial nondegenerate_matrix_conditions_hold continuous_polynomial_condition_holds_1 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := nondegenerate_matrix_conditions_hold g
  rw [l1, l1, ← ((exists_affine_fourth_power_repr _ (exists_square_decomposition_of_quartic γ).1).2 τ hτ).2.2 _ (exists_square_decomposition_of_quartic γ⁻¹).1, ← T.germ_value_mul, T.inverse_product_iterate_bound, extension_map_one, (exi_119 τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, deformed_anticommutator, -⟩ := ht τ k₁ N' shifted_commutator_sandwich_eq_zero n1
  · have sc : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
    refine ⟨k₁, shifted_commutator_sandwich_eq_zero, mul_106.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sc)).trans (h_le_8009 N)), by positivity, s, s0,
      fun i => ⟨(hs i).1, W.IntegralLinearIndependence.mono (hs i).2 ?_⟩⟩
    have is_compatible_lie_extension : (0 : ℝ) ≤ N := N.cast_nonneg
    have deformed_anticommutator : (2 : ℝ) ≤ N + 2 := by linarith
    have eta_100 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine (T.up deformed_anticommutator (by positivity) (le_trans ?_ (map_pow_and_aeval_of_map_mul_right _ _ deformed_anticommutator)) _).trans (pow_le_pow_right₀ (by linarith) h_le_2691)
    have mixed_anticommutator_eq_scaled_delta : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      rw [pow_mul]
      exact le_trans (by exact_mod_cast sc) (pow_le_pow_left₀ (by positivity) (map_pow_and_aeval_of_map_mul_right (2 * C + 1) 1 deformed_anticommutator) _)
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    refine (mul_le_mul (Nat.cast_le.2 mul_106) y2 eta_100 (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mixed_anticommutator_eq_scaled_delta C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel valuation_nat_eq_one_of_comap_eq hs
    have le := deformed_anticommutator.trans (((exponential_coordinate_list_holds g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
theorem polynomial_growth_of_matrix_bounds (hq : ∀ g M, 0 < M → ∀ T, T ∈ relation_witness_subsets g M ↔ SiegelGeometry.weighted_degree_sequence_condition.finite_witness_condition T) (good : PolynomialMatrix_4.analytic_number_field_condition_1) (pairing_bound_of_geometric_decay : PolynomialMatrix_4.analytic_bounds_of_prime_power_window) (eqn : PolynomialMatrix_4.analytic_number_field_bound) (ht : PolynomialMatrix_4.exponential_parameter_transfer) :
    PolynomialMethods.PolynomialGrowth.intermediate_matrix_condition := fun g M hM hd => by
  have g_of_lefschetz_and_symmetric_operators := good g M hM hd
  obtain ⟨e1, -⟩ := pairing_bound_of_geometric_decay g M _ g_of_lefschetz_and_symmetric_operators
  have lv : SiegelGeometry.weighted_degree_sequence_condition.Ari_100 g M := ⟨dvd_trans ⟨4, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd, ⟨_, g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion, hq g M hM⟩, g_of_lefschetz_and_symmetric_operators.exists_independent_descent, _, e1⟩
  have h := ht g M _ lv ⟨g_of_lefschetz_and_symmetric_operators.mono (PolynomialMatrix_4.le_expansion 30 _), e1, (eqn g M _ g_of_lefschetz_and_symmetric_operators lv).mono (PolynomialMatrix_4.up le_rfl)⟩
  rw [PolynomialMatrix_4.exp_iterate_add, PolynomialMatrix_4.exp_iterate_add] at h
  exact ⟨g_of_lefschetz_and_symmetric_operators.mono (PolynomialMatrix_4.up le_rfl), h⟩
end finite_scale_index.polynomial_differentiation_condition_1.T
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix Complex
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples toR PlaceSpecialization coefficient_norm_estimate nondegenerate_matrix_conditions_hold finite_type_of_open_fiber_point number_field_evaluation_estimate)
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation ThetaLevelHypotheses isi_100 valuative_differential_condition)
open analytic_on_complex_ball (sum_100 local_parameter)
open analytic_on_complex_ball.Y (grw transform_compact_domain symplectic_transform_formula action_iff_mul_action recursive_weight_bound)
open analytic_on_complex_ball.P (local_parameter_action_1)
open R (real_linear_combination coordinate_map_eq_sum)
open H (weighted_projectors_mul_inverse upper_half_plane_quadruple G complex_line_coefficient coordinate_matrix_linear_map_2 inner_product_bound_pos_2 inner_product_bound_le_one)
open N (real_pair_transform_condition)
open is_adjoint_weight_basis.PolynomialRelations_8 (filtered_section_one_iff algebraic_adjoin_of_dimension_gap)
open scoped N.monodromy_comparison_condition
theorem growth_matrix_of_analytic_polynomial (red : valuation_reduction_principle) (sg : analytic_differentiability_condition_2) (up : signed_level_equivariance) : PolynomialMethods.PolynomialGrowth.norm_le_const_mul_norm_pow := fun g M 𝒯 L₀ D r τ B q p b 𝒥 s h exists_rational_intertwiner_of_weight_vanishing Γ Y k f L hf => by
  have M0 := L₀.1
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := period_map_equivariant up s h one_pos
  obtain ⟨R, -, hR⟩ := factorial_cardinality_bound (signed_level_realization_mul L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using exists_chart_for_parameter_fiber h exists_rational_intertwiner_of_weight_vanishing L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.norm_kronecker_eq_mul 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, com_109⟩ := exists_uniform_matrix_bounds L₀
  obtain ⟨C₀, c1, e⟩ := exists_rational_intertwiner_of_weight_vanishing.isi_100
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, lift_compatibility_of_intertwining⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ lift_compatibility_of_intertwining
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, analytic_complexity_bound⟩ := u _ d3.2
  have shifted_commutator_sandwich_eq_zero := (s2 (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a) (arithmeticAction_1 δ (arithmeticAction_1 γ y)) ⟨t, t0, arithmeticAction_1 δ x, Set.mem_image_of_mem _ a2, (analytic_on_complex_ball.Y.linear_combination_equivariant weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a _).symm.subst
    (motive := fun Z => D.PeriodUniformization Z _ _) (analytic_on_complex_ball.Y.period_uniformization_of_local_parameter weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a _ (a.exists_finite_valuation_cover_2.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have mul_106 := (com_109 _ (germ_mem_adjoin ε' (rat_cast_single_one h m))).1 _ (s1 (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a))
  rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, is_adjoint_weight_basis.PolynomialRelations_8.weighted_value_action_invariant H.common_zero_iff_of_span_eq (L.1 d3.1) m ((filtered_section_one_iff.1 hf).2 _ d3.1 _ m), analytic_complexity_bound y m, H.norm_sq_eq_step_sum] at shifted_commutator_sandwich_eq_zero
  rw [weighted_theta_norm_invariant L₀ _ (rat_cast_single_one h m)] at mul_106
  generalize configuration_permutation_subgroup (SiegelGeometry.arithmeticAction_1 ε'.1 (τ y)) (S (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a)) = w at shifted_commutator_sandwich_eq_zero mul_106
  haveI : Nonempty (SiegelGeometry.FiniteRelationWitnesses g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have symmetric_shear_conjugation := inner_product_bound_pos_2 m
  have n0 := (rat_cast_single_one h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (compare_scaled_points (number_field_evaluation_estimate M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos symmetric_shear_conjugation (p * k))
  calc _ = ‖f y‖ ^ 2 * sum_100 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * sum_100 D y ^ (p * k) * (exists_fixed_tripotent_of_idempotent M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * sum_100 D y ^ (p * k) * w ^ (b * k) * (exists_fixed_tripotent_of_idempotent M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (exists_fixed_tripotent_of_idempotent M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero (by rw [exists_fixed_tripotent_of_idempotent]; positivity)
    _ = |C'| * ‖number_field_evaluation_estimate M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [exists_fixed_tripotent_of_idempotent]; ring
    _ = _ := by rw [← e y (eventual_integrality_after_extension m)]; ring
end finite_scale_index.polynomial_differentiation_condition_1.U
