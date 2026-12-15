import P.ArithmeticCompatibility_M13139
import P.HomogeneousSystemOfIntegralExtension_M19001

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticMatrix.ConjugateIntegralOrder
open MvPolynomial finite_scale_index PeriodDomainRepresentation
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (FilteredMatrixExpansion complex_point_set)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization arithmetic_lie_lift coordinate_estimate_eq coordinate_estimates_map)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}
def _root_.AlgebraicPolynomials.infinite_place_condition_1 (infinite_place_bounds_1 : ℕ) : Prop := ∀ g, differentiable_function_integral_estimate.arithmetic_index_condition infinite_place_bounds_1 g fun M => ∀ r, ∃ c : ℕ, ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, TorusCoordinateRealization M T k y →
  ∃ (𝔥 : SiegelGeometry.Lie (g + r)) (N : ℕ), is_admissible_matrix.SmallRangeSequence 𝔥 T ∧ 𝔥 ≤ arithmetic_lie_lift ⊥ T ∧ is_admissible_matrix.PolynomialExpressionBound 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
end ArithmeticMatrix.ConjugateIntegralOrder
end
noncomputable section
namespace ArithmeticMatrix.ConjugateIntegralOrder
open finite_scale_index PeriodDomainRepresentation
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (FilteredMatrixExpansion complex_point_set exists_valuation_comparison_family)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant matrix_subspace_map_condition DifferentialHeightData TorusCoordinateRealization bounded_lift_relation bounded_period_condition Gal_100 RationalAndLocalMatrixData dou_100 coordinate_estimate_eq homogeneous_of_coordinate_eq coordinate_estimates_map ht_nonneg_of_number_field height_eq_of_complex_coordinates_eq adjugate_entry_mem number_field_sup_adjoin_range)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r} {B : PeriodDomainRepresentation g}
variable (𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (C : B.D.LevelIndexedCoordinateFamily) (C' : B.E.LevelIndexedCoordinateFamily)
variable {𝒟 C C'} {K : Equ_100} (a : EmbeddingWeightHypotheses) (F : LevelFieldConditions 𝒟 C C' K) {x x' : B.P r}
include F
include a
omit a
omit F
set_option maxHeartbeats 400000 in
theorem _root_.AlgebraicPolynomials.theta_relation_of_height_hypotheses {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses) (inv_product_pos_and_le_inv_mul_pow : AlgebraicPolynomials.infinite_place_bound_1 infinite_place_bounds_1) (lc : AlgebraicPolynomials.infinite_place_condition_1 infinite_place_bounds_1) (hb : AlgebraicPolynomials.arithmetic_coefficient_bound_at_level infinite_place_bounds_1) (exists_period_growth_index : level_orbit_membership_transfer) (local_congruence_of_intertwining : AlgebraicPolynomials.arithmetic_degree_compatibility infinite_place_bounds_1) (h_arg_13969 : AlgebraicPolynomials.indexed_regular_condition infinite_place_bounds_1) (finite_set_condition_of_polynomial : AlgebraicPolynomials.arithmetic_height_bound_at_level infinite_place_bounds_1) (S : DerivationEmbeddingInvariance)
    (mk : AlgebraicPolynomials.even_theta_bound infinite_place_bounds_1 S) (exists_nonzero_specialization_factor : AlgebraicPolynomials.even_theta_relations_hold infinite_place_bounds_1 S) (level_product_equiv : even_theta_relation_condition_1 S) (valuation_condition_of_embedding_weights : even_theta_relations_condition_6 S) (embedding_weight_criterion : even_theta_height_alternative S) (complex_of_rooted_direction_system : theta_relations_field_condition S) : AlgebraicPolynomials.theta_degree_condition_1 infinite_place_bounds_1 S := by
  classical
  intro g
  refine differentiable_function_integral_estimate.arithmetic_index_condition.mono (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lb.good g) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (local_congruence_of_intertwining g) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (h_arg_13969 g) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (finite_set_condition_of_polynomial g) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (hb g)
    (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (inv_product_pos_and_le_inv_mul_pow g) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lc g) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (mk g) (exists_nonzero_specialization_factor g))))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, local_congruence_of_intertwining, h_arg_13969, finite_set_condition_of_polynomial, hb, inv_product_pos_and_le_inv_mul_pow, lc, mk, exists_nonzero_specialization_factor⟩ r 𝔲 𝒟 lie_word_functional_list B E V even_coordinate_form hV
  have A := SiegelGeometry.ArithmeticMatrixTheory.transformation_condition_of_mem a.G.f.siegel_algebra_condition
  have hu : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲 := 𝒟.symm
  have bs := ((S.C B.D).base M M0 lie_word_functional_list).1
  have hV' := is_admissible_matrix.closed_mono_coefficients (Set.subset_univ _) hV
  obtain ⟨⟨_, dyadic_quadratic_valuation_bound⟩, -⟩ := local_congruence_of_intertwining r 𝔲 𝒟 lie_word_functional_list B _ _ _ bs
  obtain ⟨ζ, h_arg_12272, exists_nonzero_specialization_factor⟩ := exists_nonzero_specialization_factor r 𝔲 𝒟 lie_word_functional_list B
  obtain ⟨ζ', h_arg_1059, mk⟩ := mk r 𝔲 𝒟 lie_word_functional_list B
  have finite_place_chordal_distance_properties := (a.G.f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ dyadic_quadratic_valuation_bound exists_nonzero_specialization_factor).2.2
  replace h_arg_13969 := h_arg_13969 r 𝔲 𝒟 lie_word_functional_list B _ _ _ bs V hV'
  obtain ⟨K, _, transpose_mul_transfer, h_le_8508, F⟩ : ∃ (K : Equ_100) (_ : NumberField K), (∀ ⦃t⦄, t ∈ E → t ∈ K) ∧ ζ ∈ K ∧ LevelFieldConditions 𝒟 (S.C B.D) (S.C B.E) K := by
    let E₀ : Equ_100 := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
    have prime_power_coordinate_2 : NumberField E := ⟨⟩
    have : NumberField E₀ := prime_power_coordinate_2
    have m := adjugate_entry_mem E₀ ![dou_100 M, ζ, ζ', (S.C B.D).ζ 3, (S.C B.D).ζ M, (S.C B.E).ζ 3]
    exact ⟨_, number_field_sup_adjoin_range E₀ fun i => by
      fin_cases i
      exacts [is_admissible_matrix.galois_equivariant_correspondence_growth.double_pair_locus_is_algebraic M0, h_arg_12272, h_arg_1059, ((S.C B.D).base 3 three_pos dvd_rfl).2, ((S.C B.D).base M M0 lie_word_functional_list).2,
        ((S.C B.E).base 3 three_pos dvd_rfl).2], le_sup_left (a := E₀), m 1, M0, lie_word_functional_list, hg.exists_independent_descent, m 0, m 3, m 4, m 5,
      fun σ s x x' c => (mk σ (s _ (m 2)) x c.1).2 x' c⟩
  obtain ⟨n, hn⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.valuation_growth_sequence_bound a.G a.l a.b hg 𝒟
  obtain ⟨c1, inv_product_pos_and_le_inv_mul_pow⟩ := inv_product_pos_and_le_inv_mul_pow r
  obtain ⟨c2, level_product_equiv⟩ := level_product_equiv B.D
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, embedding_weight_criterion⟩ := embedding_weight_criterion B.E
  obtain ⟨c, l1, exists_square_decomposition_of_quartic, exi_119⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ curve_point_vanishing_of_fiber_hypotheses ≤ c := ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses, by omega⟩
  obtain ⟨tot_100, lc⟩ := lc r
  obtain ⟨nat_matrix_cast, valuation_condition_of_embedding_weights⟩ := valuation_condition_of_embedding_weights B.D
  obtain ⟨extension_set_of_finset, operators_commute, h_loc_19327, exists_period_growth_index⟩ := exists_period_growth_index _ (S.C B.D) M M0 lie_word_functional_list
  obtain ⟨C, finite_set_condition_of_polynomial⟩ := finite_set_condition_of_polynomial r 𝔲 𝒟 lie_word_functional_list B _ _ _ bs V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨μ, _, α, 𝒢, g1, g2⟩ := exi_113 (K := K) (is_admissible_matrix.closed_mono_coefficients transpose_mul_transfer hV)
  obtain ⟨analytic_matrix_condition_17, hb⟩ := hb r 𝔲 𝒟 _ 𝒢 g1
  obtain ⟨continuous_dbar_norm_sq_sum, van_200⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.PowerSeriesFrobeniusLift.scaled_ball_mean_le_integral a.G.f.siegel_algebra_condition K
  obtain ⟨N, is_compatible_lie_extension, exists_level_fixing_number_field⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.PowerSeriesFrobeniusLift.exists_level_fixing_number_field K
  obtain ⟨total_degree_X_and_coeff_le_one, residue_coordinate_1, complex_of_rooted_direction_system⟩ := auxiliary_bound_of_lie_height (B := B) (M := M) a b complex_of_rooted_direction_system hu
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 1 + |analytic_matrix_condition_17| + |nat_matrix_cast| + |extension_set_of_finset| + n ^ 3 * (1 + 4 * |C|) + n := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 14 * P ^ 4 := ⟨_, rfl⟩
  have differential_field_condition_11 : 2 ≤ β := by
    linarith [one_le_pow₀ (show 1 ≤ P by rw [hP]; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have exists_preimage_of_mem_degree_zero : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith
  obtain ⟨IsRationalIsomorphismWithDenominators, h_loc_15412⟩ := inv_product_pos_and_le_inv_mul_pow _ exists_preimage_of_mem_degree_zero
  have height_one_prime_weight := Real.log_natCast_nonneg N
  have lL := Real.log_natCast_nonneg operators_commute
  have α0 := ht_nonneg_of_number_field α
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have eventually_zero_of_wronskian_eq_zero : 0 ≤ W := by rw [hW]; positivity
  refine ⟨⌈((n + 14 * P ^ 4 * (|continuous_dbar_norm_sq_sum| + Real.log N + n ^ 3 * (Real.log operators_commute + W) + (n + 1) * W + 1 + ht α + |extension_set_of_finset|) + 2) *
    finrank ℚ K ^ (2 * c + 2)) ^ tot_100⌉₊ + total_degree_X_and_coeff_le_one * finrank ℚ K ^ residue_coordinate_1 + (IsRationalIsomorphismWithDenominators + ⌈((β * 2 ^ 0) ^ 2) ^ c2⌉₊), (2 * c + 2) * tot_100 + residue_coordinate_1,
    fun d p hp dl off_diagonal_entry_eq_zero => or_iff_not_imp_right.2 fun h_arg_3936 => ?_⟩
  have pm : p ∈ B.X r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, CompatibleLevelOperators, nm, hn⟩ := hn p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have summand_witt_lift : x ∈ B.X r := ⟨CompatibleLevelOperators.1, ex ▸ pm.2⟩
  have cusp_norm_bounds : ∀ {κ : Type} (v : κ → ℂ), HomogeneousEliminationData v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have matrix_tuple_value : HomogeneousEliminationData (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M) p) (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M) x) :=
    homogeneous_elimination_comp ((𝒟.sep _ pm.1 _ CompatibleLevelOperators.1).2 (is_admissible_matrix.mem_orbit_closure_of_mem _ CompatibleLevelOperators)) (ex ▸ cusp_norm_bounds _)
  obtain ⟨valuation_extension_of_weighted_sequences, complex_coordinate_transform_1⟩ := (((finite_place_chordal_distance_properties (RingEquiv.refl ℂ) rfl).2 p x ⟨pm, summand_witt_lift, matrix_tuple_value⟩).2 E fun _ _ => rfl).2 V hV
  obtain ⟨d1, k, _, hk, scaled_product_le⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.finite_conjugates_of_integral_tuple A E K transpose_mul_transfer dl (coordinate_estimate_eq matrix_tuple_value)
  have coordinate_bilinear_form : K ≤ k := hk ▸ le_sup_left
  obtain ⟨m1, dot_product_singleton_words⟩ := F.pow_mul_mem_of_span_mul_le a summand_witt_lift coordinate_bilinear_form fun i => hk ▸ adjugate_entry_mem K _ i
  obtain ⟨h_loc_23158, eta_nat_add⟩ := hn k (coordinate_bilinear_form F.z) m1
  have h_loc_6610 : ∀ (σ : ℂ ≃+* ℂ) x', (∀ t ∈ K, σ t = t) → FilteredMatrixExpansion (B.X r) (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M)) σ x x' →
      ¬ bounded_period_condition 𝔲 IsRationalIsomorphismWithDenominators x'.1 ∧ ¬ H.projective_point_field_condition B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c2) := fun σ x' s exists_alg_equiv_of_fixed_values => not_or.1 fun u => by
    refine h_arg_3936 ⟨σ, x', fun t m => s t (transpose_mul_transfer m), ⟨pm, exists_alg_equiv_of_fixed_values.2.1, homogeneous_of_coordinate_eq (fun z => dyadic_quadratic_valuation_bound.ne p pm (funext fun i => by
      simpa using congrFun z i)) (by rw [coordinate_estimates_map exists_alg_equiv_of_fixed_values, coordinate_estimate_eq matrix_tuple_value]; ext i; simp [definable_coordinate_bounds])⟩, u.imp
      (fun ⟨𝔫, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ => ⟨𝔫, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, is_admissible_matrix.homogeneous_bound_prod_pow eight_mul_sq_le_add_three_cube (le_add_left le_self_add)⟩) fun ⟨U, Y, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ =>
        ⟨U, Y, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_add_left le_add_self)))⟩⟩
  obtain ⟨integral_matrix_hypotheses_of_growth, exists_bezout_on_zero_locus⟩ := h_loc_6610 (RingEquiv.refl ℂ) x (fun _ _ => rfl) ⟨summand_witt_lift, summand_witt_lift, cusp_norm_bounds _⟩
  clear h_arg_3936
  replace h_loc_23158 : ∀ i, IsAlgebraic ℚ (exists_unique_adic_variable_lift 𝒟 (S.C B.D) (S.C B.E) x i) := Sum.rec h_loc_23158 fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, dot_product_singleton_words i⟩ : k))
  obtain ⟨k₁, _, h_arg_14589, h_mem_878, eta_nat_add, h_arg_1429⟩ : ∃ (k₁ : Equ_100) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, exists_unique_adic_variable_lift 𝒟 (S.C B.D) (S.C B.E) x i ∈ k₁) ∧
      (RationalAndLocalMatrixData k (exists_unique_adic_variable_lift 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n ∧ finrank ℚ k₁ ≤ n * finrank ℚ k := by
    have := number_field_sup_adjoin_range k h_loc_23158
    have u : (RationalAndLocalMatrixData k (exists_unique_adic_variable_lift 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (dot_product_singleton_words i)).trans (s' _ (dot_product_singleton_words i)).symm))
      (is_admissible_matrix.galois_equivariant_correspondence_growth.finite_and_ncard_le_finrank k _ fun i => adjugate_entry_mem k (exists_unique_adic_variable_lift 𝒟 (S.C B.D) (S.C B.E) x) (Sum.inl i)).1).trans eta_nat_add
    exact ⟨_, this, le_sup_left, adjugate_entry_mem k _, u, is_admissible_matrix.galois_equivariant_correspondence_growth.valuation_comparison_iff A k h_loc_23158 u⟩
  obtain ⟨y, homogeneous_system_of_integral_extension⟩ : ∃ y, TorusCoordinateRealization M x.1 k₁ y := ⟨_, (F.homogeneous_system_of_integral_extension summand_witt_lift (coordinate_bilinear_form.trans h_arg_14589) h_mem_878).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = definable_coordinate_bounds ((S.C B.D).θ M x.2) i := ⟨fun i => ⟨_, dot_product_singleton_words (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, dependent_pair_germ_bound, finite_prime_condition_of_max_valuation_diff⟩, lv⟩ := exists_period_growth_index _ summand_witt_lift.2 k ω (coordinate_bilinear_form F.unit_equation_ratio_height_le) (coordinate_bilinear_form F.blo_106) hω
  obtain ⟨h_loc_21711, h_arg_6406⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.finite_and_ncard_le_finrank K k fun i => dot_product_singleton_words (.inl i)
  obtain ⟨𝒮, h_arg_627, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = RationalAndLocalMatrixData K (definable_coordinate_bounds (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M) x)) \ {definable_coordinate_bounds (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M) x)} ∧
      𝒮.card ≤ finrank ℚ k := ⟨h_loc_21711.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ h_loc_21711.diff]; exact (Set.ncard_le_ncard Set.diff_subset h_loc_21711).trans h_arg_6406⟩
  have h_le_8259 : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, sublattice_degree_inequalities, two_mul_I_ne_zero⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.exists_level_assignment 𝒮 (fun i coordinate_values => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ t ∈ K, σ t = t) ∧
      FilteredMatrixExpansion (B.X r) (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧ definable_coordinate_bounds (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M) x') = coordinate_values ∧
      bounded_lift_relation 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ ScaleDominates B.E (((β * 2 ^ i) ^ 2) ^ c) (B.image_kernel_factorizations x') (B.image_kernel_factorizations x)) |C| β I (by linarith)
    (abs_nonneg C) (fun i s _ hS => by
      have log_product_ratio_le_matrix_bound : 2 ≤ β * 2 ^ i := differential_field_condition_11.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      refine integral_coordinate_specialization log_product_ratio_le_matrix_bound (fun f => finite_set_condition_of_polynomial x summand_witt_lift (SiegelGeometry.F.dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M))) (map_aeval_eq_zero_of_ker_le M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans log_product_ratio_le_matrix_bound)))) s fun t ht => ?_
      obtain ⟨x', ⟨σ, hσ, exists_alg_equiv_of_fixed_values⟩, e, nb⟩ := hS t ht
      obtain ⟨e', eq_zero_of_forall_lie_eq_zero⟩ := (finite_place_chordal_distance_properties σ (hσ _ h_le_8508)).2 x _ exists_alg_equiv_of_fixed_values
      obtain ⟨v, j⟩ := (eq_zero_of_forall_lie_eq_zero E fun t m => hσ t (transpose_mul_transfer m)).2 V hV
      exact ⟨x', ⟨v.1 (valuation_extension_of_weighted_sequences.1 hp), e', nb⟩, fun u => off_diagonal_entry_eq_zero (complex_coordinate_transform_1 (j u)), e⟩)
    ((Nat.cast_le.2 cS).trans (sublattice_degree_inequalities.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have frame_residual := ht_nonneg_of_number_field y
  have z0 := ht_nonneg_of_number_field z
  have mul_mem_both : 0 ≤ field_height_constant k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have pol_105 : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + field_height_constant k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + field_height_constant k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s tez_100 twm_100 analytic_tensor_entry => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right tez_100 (sq_nonneg _)) ((scaled_from_cols_weight_le differential_field_condition_11 two_mul_I_ne_zero u v).2.2.2 s twm_100 analytic_tensor_entry)
  have mem_102 := fun i u c' v w tez_100 => le i u c' v w 0 tez_100 le_rfl (sq_nonneg _)
  simp only [add_zero] at mem_102
  have e1 := van_200 _ _ k 𝒮 (fun t => Real.log N + n ^ 3 * ((ht y + ht z + field_height_constant k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log operators_commute + Y)))
    hk h_arg_627 fun coordinate_values h' k' _ transfer_of_algebraic_independent_images h_mem_1746 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := h_arg_627.le h'
      obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := hj fun i => σ₀ (definable_coordinate_bounds (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M) x) i)
      refine is_admissible_matrix.galois_equivariant_correspondence_growth.adjoin_range_compositum_bound A a.wt K k k' hk is_compatible_lie_extension exists_level_fixing_number_field h_loc_23158 eta_nat_add s0 transfer_of_algebraic_independent_images h_mem_1746 (by positivity) fun σ s1 s2 k₃ _ h_lt_204 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 => ?_
      generalize j _ = i at derivation_coordinate_eq_sum deriv_eq_sub_base_value ⊢
      obtain ⟨x', exists_alg_equiv_of_fixed_values, e⟩ := F.exists_alg_equiv_of_fixed_values a s1 summand_witt_lift
      have e' := (coordinate_estimates_map exists_alg_equiv_of_fixed_values).trans (funext s2)
      obtain ⟨p1, bracket_quadratic_form_le⟩ := F.homogeneous_system_of_integral_extension summand_witt_lift (coordinate_bilinear_form.trans h_lt_204) ad_cube_apply_eq_ad_apply
      obtain ⟨p2, definable_formula_exists_arrays⟩ := F.homogeneous_system_of_integral_extension exists_alg_equiv_of_fixed_values.2.1 (coordinate_bilinear_form.trans h_lt_204) (e ▸ number_field_polynomial_data_2)
      have hy := (height_eq_of_complex_coordinates_eq a.h0 fun i => (p1.2.2 i).trans (homogeneous_system_of_integral_extension.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + field_height_constant k by linarith)
      have hz := (height_eq_of_complex_coordinates_eq a.h0 fun i => (bracket_quadratic_form_le.2 i).trans (dependent_pair_germ_bound.2 i).symm).trans_le (show ht z ≤ ht y + ht z + field_height_constant k by linarith)
      have A2 := (scaled_from_cols_weight_le differential_field_condition_11 two_mul_I_ne_zero derivation_coordinate_eq_sum l1).2.1.trans' differential_field_condition_11
      rw [← e]
      rcases deriv_eq_sub_base_value with rfl | quadratic_forms_eq_sum_embeddings
      · by_cases o : x'.1 ∈ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) x.1)
        · refine is_admissible_matrix.galois_equivariant_correspondence_growth.DifferentialHeightData.mono (differential_height_of_unit_implication a.wt h_loc_19327 ((level_product_equiv _ exists_preimage_of_mem_degree_zero _ _ k₃ _ bracket_quadratic_form_le definable_formula_exists_arrays.1).resolve_left exists_bezout_on_zero_locus) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨coordinate_condition_reindex_1 m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.nonproportional_of_distinct_unit_residues summand_witt_lift exists_alg_equiv_of_fixed_values.2.1 (e'.trans_ne ne) o ((lv _ exists_alg_equiv_of_fixed_values.2.1.2 O v (coordinate_condition_reindex_1 m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith [mem_102 0 derivation_coordinate_eq_sum _ exists_square_decomposition_of_quartic _ hz]
        · exact ((h_loc_15412 𝔲 _ _ k₃ _ _ hu p1 p2).2.resolve_right (h_loc_6610 _ _ s1 exists_alg_equiv_of_fixed_values).1).mono (fun O m => ⟨coordinate_condition_reindex_1 m .inl, trivial, .inl o⟩)
            (by linarith [mem_102 0 derivation_coordinate_eq_sum _ l1 _ hy])
      obtain ⟨_, real_imag_entry_realizations⟩ := inv_product_pos_and_le_inv_mul_pow _ A2
      rcases (real_imag_entry_realizations 𝔲 _ _ k₃ _ _ hu p1 p2).1 with w | ⟨𝔮, N₁, tez_100, w⟩
      · exact w.mono (fun O m => ⟨coordinate_condition_reindex_1 m .inl, trivial⟩) (by linarith [mem_102 i derivation_coordinate_eq_sum _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := conjugate_field_condition σ hk (k₃ := k₃) (fun t u => (s1 t u).symm ▸ h_lt_204 (coordinate_bilinear_form u)) fun i => number_field_polynomial_data_2 (.inr (.inl i))
      rcases embedding_weight_criterion _ A2 _ _ k₀ (k ⊔ k₀) ⟨map_mem_base_domain exists_alg_equiv_of_fixed_values.2.1, inferInstance, s1 _ F.h_le_963 ▸ map_ring_bifiltration_exp_mul_exp _ (coordinate_bilinear_form F.h_le_963), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.block_matrix_complexity_bound s1 exists_alg_equiv_of_fixed_values) (s, t)) (map_ring_bifiltration_exp_mul_exp _ (dot_product_singleton_words (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨map_mem_base_domain summand_witt_lift, inferInstance,
          le_sup_left (a := k) (coordinate_bilinear_form F.h_le_963), fun s t => le_sup_left (a := k) (dot_product_singleton_words (.inr (.inr (.inr (s, t)))))⟩ with ⟨U, N₂, v⟩ | v
      · exact (quadratic_forms_eq_sum_embeddings ⟨x', ⟨σ, s1, exists_alg_equiv_of_fixed_values⟩, e', ⟨𝔮, N₁, tez_100.trans (scaled_from_cols_weight_le differential_field_condition_11 two_mul_I_ne_zero derivation_coordinate_eq_sum l1).2.2.1, w⟩, U, N₂, v.1, v.2.1, v.2.2.1,
          v.2.2.2.1.trans (scaled_from_cols_weight_le differential_field_condition_11 two_mul_I_ne_zero derivation_coordinate_eq_sum exi_119).2.2.1, v.2.2.2.2⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le h_lt_204 lie_bracket_matrix_intertwine)).1 v).mono (fun O m => matrix_subspace_map_of_coordinates (coordinate_condition_reindex_1 m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith [le i derivation_coordinate_eq_sum _ exi_119 (field_height_constant k₀) _ (by linarith) (Nat.cast_nonneg _) f2])
  have diagonal_exponent_le_add_one : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + field_height_constant k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + field_height_constant k) / β + Y :=
    fun c' v u w => (mem_102 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (scaled_from_cols_weight_le differential_field_condition_11 two_mul_I_ne_zero (Nat.zero_le _) v).2.1) le_rfl)
  have e2 := valuation_condition_of_embedding_weights _ k z _ dependent_pair_germ_bound (((level_product_equiv _ exists_preimage_of_mem_degree_zero _ _ k z dependent_pair_germ_bound dependent_pair_germ_bound.1).resolve_left exists_bezout_on_zero_locus).mono (fun _ => .inl) (diagonal_exponent_le_add_one _ exists_square_decomposition_of_quartic _ (by linarith)))
  have spe_100 := hb k k₁ (Sum.elim (fun i => ⟨_, coordinate_bilinear_form (α i).2⟩) ω) {T | (T, x.2) ∈ V} ((g2 _ summand_witt_lift.2 (bs.model.ne _ summand_witt_lift.2)).trans (by
      rw [show Sum.elim (fun i => (α i : ℂ)) (definable_coordinate_bounds ((S.C B.D).θ M x.2)) = fun i => ((Sum.elim (fun i => ⟨_, coordinate_bilinear_form (α i).2⟩) ω : _ → k) i : ℂ)
        from funext (Sum.rec (fun _ => rfl) fun i => (hω i).symm)])) x.1 (valuation_extension_of_weighted_sequences.1 hp) y _ (coordinate_bilinear_form F.z) m1 homogeneous_system_of_integral_extension nm
    (h_arg_13969 x (valuation_extension_of_weighted_sequences.1 hp) fun u => off_diagonal_entry_eq_zero (complex_coordinate_transform_1 u)) (((a.wt k).2.2.2 k₁ _ _ n h_arg_14589).2 h_arg_1429 (((h_loc_15412 𝔲 _ _ k₁ y y hu homogeneous_system_of_integral_extension homogeneous_system_of_integral_extension).2.resolve_right integral_matrix_hypotheses_of_growth).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, trivial, .inr u⟩) (diagonal_exponent_le_add_one _ l1 _ (by linarith))))
  rw [show ht (Sum.elim (fun i => ⟨_, coordinate_bilinear_form (α i).2⟩) ω : _ → k) = ht α + ht ω by
    rw [← height_eq_of_complex_coordinates_eq a.h0 (y := α) (y' := fun i => (⟨_, coordinate_bilinear_form (α i).2⟩ : k)) fun _ => rfl]
    simp only [ht, Fintype.sum_sum_type, add_div, Sum.elim_inl, Sum.elim_inr]] at spe_100
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  have directional_and_weierstrass_derivations : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 h_le_8259
  have integral_polynomial_hypothesis_of_aux_conditions := exists_exponential_counting_parameters (Z := (finrank ℚ k : ℝ) ^ (2 * c + 2)) (W := W) frame_residual z0 (ht_nonneg_of_number_field ω) mul_mem_both (Nat.cast_nonneg n) directional_and_weierstrass_derivations height_one_prime_weight lL α0 pol_105
    (Nat.cast_le.2 cS) (pow_le_pow_right₀ directional_and_weierstrass_derivations le_add_self) (by
      rw [hY, mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ directional_and_weierstrass_derivations (by omega)) eventually_zero_of_wronskian_eq_zero) hP (sj.trans_eq (by rw [hβ])) e1 (hβ ▸ e2) finite_prime_condition_of_max_valuation_diff (hβ ▸ spe_100)
  obtain ⟨𝔥, N', s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := lc _ k₁ y homogeneous_system_of_integral_extension
  refine complex_of_rooted_direction_system p x.1 𝔥 N' k pm CompatibleLevelOperators s1 s2 mul_vec_eq_zero_of_det_ne_zero (fun i => ex ▸ dot_product_singleton_words (.inr (.inr (.inr i)))) _ (add_mul_pow_le_scaled_ceil_bound d1 (by positivity) scaled_product_le (determinant_product_equations_of_pos.trans
    (pow_le_pow_left₀ (by positivity) (le_trans ?_ integral_polynomial_hypothesis_of_aux_conditions) _)))
  have : (finrank ℚ k₁ : ℝ) ≤ n * finrank ℚ k := by exact_mod_cast h_arg_1429
  linarith
end ArithmeticMatrix.ConjugateIntegralOrder
end
