import P.DistLeOfRareResidueError_M13224
import P.AlgebraicRelationOfCofiniteSpecializat_M15755
import P.EventuallyConstantAdjoinOfUltralimit_M44693

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
open Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.bounded_integral_flat_relation finite_scale_index.fib_100.InvariantSubmodule
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open W (aeval_eq_zero_iff_of_prime_relation TaggedMatrixPreservation)
open analytic_matrix_data.ProjectiveCoordinates (mapped_relation_iff_coeff_eq_zero)
variable {D : IsHypersurfacePresentation}
theorem exists_bounded_filtration_witness {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {S : DerivationEmbeddingInvariance} (sz : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D valuation_filtration_piece) (exists_rational_intertwiner_of_weight_vanishing : PolynomialMethods.number_field_polynomial_bound.polynomial_group_condition S D D.n valuation_filtration_piece) (c : polynomial_differentiation_condition_1.has_valuation_pullback_bounds D) :
    ∃ w r z, ∃ Δ ≤ PolynomialMethods.A 9 valuation_filtration_piece, TaggedMatrixPreservation D 3 w (r := r) z Δ := by
  have := PolynomialMethods.NumberFieldPolynomials_5.abs_det_le_of_expression_bound definable_vector_combination sz
  obtain ⟨_, _, _, _, h⟩ := exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) 3 c.cut.exists_limit_polynomial_system.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) trace_ratio_one).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, e⟩
theorem finite_matrix_of_analytic_ball (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (sum_vanishes_iff_on_uniqueness_sets : hypersurface_action_compatibility) (S : DerivationEmbeddingInvariance) : PolynomialMethods.number_field_polynomial_bound.reduction_finite_matrix_condition S := by
  intro fr D valuation_filtration_piece cr derivation_eq_on_transcendence_basis exists_rational_intertwiner_of_weight_vanishing
  have definable_vector_combination := derivation_eq_on_transcendence_basis.exi_138
  have := derivation_eq_on_transcendence_basis.sz.1
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  obtain ⟨w, r, z, Δ, _, E⟩ := exists_bounded_filtration_witness definable_vector_combination derivation_eq_on_transcendence_basis.sz exists_rational_intertwiner_of_weight_vanishing cr
  obtain ⟨c, PP, re, -, separating_coordinates_smul, -⟩ := PolynomialMethods.number_field_polynomial_bound.B.dist_le_of_rare_residue_error derivation_eq_on_transcendence_basis.red
  obtain ⟨c1, _, exists_factorial_unit_bound⟩ := derivation_eq_on_transcendence_basis.exists_bounded_coordinate_translates
  obtain ⟨c2, _, el⟩ := derivation_eq_on_transcendence_basis.number_field_property_of_siegel
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, _, fx⟩ : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.number_field_polynomial_bound.indexed_row_scaling_specialization D.n 1 c := ⟨_, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, (fr D.n).2.2.2.2 1⟩
  obtain ⟨s, _, hs⟩ := PolynomialMethods.number_field_polynomial_bound.B.exists_uniform_structure_bound definable_vector_combination derivation_eq_on_transcendence_basis.sz
  obtain ⟨Y, hY, self_adjoint_lie_projection_reindex⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (valuation_filtration_piece * T ^ 2 + D.n + 2) ^ c1) ∧ weighted_norm_bound Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply weighted_norm_bound.add | apply weighted_norm_bound.mul | apply weighted_norm_bound.pow⟩
  have : Y 2 ≤ PolynomialMethods.A 9 valuation_filtration_piece := by rw [hY]; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  obtain ⟨e, analytic_at_of_local_condition, he⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_polynomial_growth_exponent (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ curve_point_vanishing_of_fiber_hypotheses)
    (by repeat' first | exact self_adjoint_lie_projection_reindex | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply weighted_norm_bound.add | apply weighted_norm_bound.mul | apply weighted_norm_bound.pow)
  refine ⟨e, analytic_at_of_local_condition.trans (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun y U B M o de bifiltration_and_deriv_compatibility_of_over M0 lie_word_functional_list => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ
  refine bounded_transcendence_of_action cn uniform_bound_self_adjoint_integral_matrix lv lie_compatible_arithmetic_action hγ (count_le_succ_height_mul_pi D U y o).2.2.2.1 ?_
  replace o := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).1
  replace de := local_approximation_bound.matrix_condition_map g de
  replace bifiltration_and_deriv_compatibility_of_over : finite_scale_index.E.conjugate_orbit_condition D (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) := bifiltration_and_deriv_compatibility_of_over.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ exists_congruent_lift_of_small_coordinates ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec]
    rw [← valuation_compatible_homogeneous g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (lift_mul_inv_and_inv_mul γ).2, ← mulVec_mulVec, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [valuation_compatible_homogeneous g]
  generalize U.map (inv_height_bound_iff_mul_mem γ).mulVecLin = U at o de bifiltration_and_deriv_compatibility_of_over
  generalize arithmeticAction_1 γ y = y at o hr
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := gen count_le_succ_height_mul_pi o bifiltration_and_deriv_compatibility_of_over
  obtain ⟨t, x, m, p, n, b⟩ := exists_factorial_unit_bound U y _ _ G o (bounded_integral_flat_relation.mono (separating_coordinates_smul P hP U y B hr o de).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, -, eight_mul_sq_le_add_three_cube⟩ := (el x m.1 t _ (exists_bounded_annihilating_polynomials p)).2 (bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares b fun i => bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := polynomial_bound_by_sixth_power.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eval_algebra_map_commutes (fun b => (eight_mul_sq_le_add_three_cube b).2) (exists_bounded_annihilating_polynomials p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ fixes_complex_span (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [fixes_complex_span, sub_mulVec, sub_eq_zero]) (eight_mul_sq_le_add_three_cube b)
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := conjugate_projector_intertwining count_le_succ_height_mul_pi polynomial_continuity_2 ((polynomial_continuity_2 D U y o).1 x m).1 p (lie_compatible_of_small_range (d2 0).1) z fun b q => lift_compatibility_of_intertwining _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [BoundedTranscendenceData, ← l1, ← exists_square_decomposition_of_quartic] at k
  rw [Fin.sum_univ_one] at d1
  refine bounded_transcendence_mono (sum_vanishes_iff_on_uniqueness_sets D w r _ Δ M _ y x _ E M0 lie_word_functional_list (count_le_succ_height_mul_pi D U y o).2.2.2.1 ⟨m.1, derivation_residue_set_le_iff.2 (derivation_space_le le_rfl) m.2⟩
    (bounded_transcendence_mono k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr
end finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
namespace finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
open Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.bounded_integral_flat_relation finite_scale_index.fib_100.InvariantSubmodule finite_scale_index.fib_100.descends_to_subfield
open SiegelGeometry (real_matrix_of_int)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 count_1)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : IsHypersurfacePresentation}
theorem wronskian_of_filtration {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (_ : D.n ≤ valuation_filtration_piece)
    (cont_diff_at_smul_fderiv_apply : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_family_2 D c) {Cb : ℝ} (_ : ⌈Cb⌉₊ ≤ valuation_filtration_piece) (c : ℝ) : ∃ k ≤ PolynomialMethods.A 20 valuation_filtration_piece, ∀ P P', PolynomialMethods.number_field_polynomial_bound.B.hypersurface_transform_bound D P c valuation_filtration_piece → PolynomialMethods.number_field_polynomial_bound.B.hypersurface_transform_bound D P' c valuation_filtration_piece →
    PolynomialMethods.number_field_polynomial_bound.B.matrix_pair_polynomial_bound D P P' c Cb → PolynomialMethods.number_field_polynomial_bound.B.matrix_pair_polynomial_bound D P' P' c Cb → ∀ y U (B : ℕ), D.CompatibleValuationFamily P c y → D.ultrafilter_bounded U y → D.subalgebra_compatibility U B →
    ∃ S : Finset (complex_coordinate_condition D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y, ∀ γ ∈ D.norm_kronecker_eq_mul 3, fib_100.ComplexVectorPairData D (D.exists_common_valuation_denominator U) t x →
      |killing_pairing_ne_zero D t t| ≤ B → D.CompatibleValuationFamily P' c (arithmeticAction_1 γ x) → arithmeticAction_1 γ x ∈ S := by
  obtain ⟨a, _, ha⟩ := cont_diff_at_smul_fderiv_apply
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  obtain ⟨k, kl, hk⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_pow_bound_nat_polynomial ((2 * (C valuation_filtration_piece * (((C valuation_filtration_piece * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈Cb⌉₊ * (.X + 1) + C ⌈Cb⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk kl
  simp only [Fintype.card_prod, Fintype.card_fin] at kl
  refine ⟨k, kl.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun P P' h1 h2 h3 h4 y U B r inu_100 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, option_equiv_left_rename_some, -⟩ := count_le_succ_height_mul_pi D U y inu_100.1
  obtain ⟨s, v, complex_coordinate_components, -⟩ := h1 U y B r inu_100.1 d
  obtain ⟨N, nb, derivation_eq_on_transcendence_basis⟩ := (ha (D.exists_common_valuation_denominator U) _ ((ha U _ s).2 ⊥ (show (⊥ : RootCorootAxioms D.n) ≤ _ from bot_le)).2).1 y option_equiv_left_rename_some
  obtain ⟨S, S1, paired_coordinate_locus_1⟩ := count_1 (valuation_filtration_piece * N ^ 2 + ⌈Cb⌉₊ * (B + 1) + ⌈Cb⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : complex_coordinate_condition D.n ℝ) => ∃ V t, D.lie_subspace_compatible V p ∧ D.HomogeneousMetricData V N (of fun i j => d (0, i, j)) ∧
      fib_100.ComplexVectorPairData D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - real_matrix_of_int (of fun i j => d (2, i, j)) *ᵥ y ∈ derivation_residue_set V) (by
    rintro d p q ⟨V, t, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ ⟨V', t', evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩
    obtain rfl := le_antisymm (pow_le_restrict_scalars a2 a1 fun _ => (blm_100.2 _).1) (pow_le_restrict_scalars blm_100 evr_100 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_injective_1 D.mem
      (by rw [adjoint_int_cast, adjoint_int_cast, le_one_sub_inv_mul, par_102] : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t'))) i)
    refine complex_vector_pair_unique polynomial_continuity_2 evr_100 ⟨a1.1, ((derivation_residue_set V).smul_mem_iff (ad_sq_sub_two_i_smul_ad_eq_zero complex_coordinate_components).ne').1 ?_⟩ a3 def_100
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem iterate_two_pow_le_ack auxiliary_height_bound)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g ((polynomial_continuity_2 D _ y option_equiv_left_rename_some).1 x m).1).1
  obtain ⟨-, v', h_loc_3365, evr_100⟩ := h2 _ _ N r' o' (local_approximation_bound.matrix_condition_map g derivation_eq_on_transcendence_basis)
  have p' := vector_pair_action g pi
  have blm_100 := h4 _ _ _ _ (B + 1 : ℕ) r' r' (ad_kernel_stable (exists_bounded_annihilating_polynomials p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← dot_killing_mul_vec_eq_trace_2, ← killing_pairing_ne_zero, killing_form_invariant_1 g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have def_100 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, transpose_mul, mul_assoc, form_matrix_transform g, ← mul_assoc, transpose_mul_form_eq_form_mul complex_coordinate_components (eq_zero_of_mem_kernel inu_100 m).1, ← mul_assoc]
    refine congrArg (· * _) (exists_endomorphism_of_transcendence_basis fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, local_approximation_bound.bilinear_form_eq_trace, local_approximation_bound.bilinear_form_eq_trace, local_approximation_bound.affine_mul_vec_eq_of_residue (count_le_succ_height_mul_pi D _ y option_equiv_left_rename_some).2.2.2.1 m.2
      (derivation_residue_set_le_iff.2 (derivation_space_le le_rfl) (analytic_composition_bound complex_coordinate_components b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact closed_pair_orbit_bound complex_coordinate_components inu_100.1)
  refine paired_coordinate_locus_1 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_loc_3365, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(evr_100 i j).trans (Nat.cast_le.2 (by omega)), (conjugate_commutation_criterion (blm_100 i j)).trans (Nat.cast_le.2 (by omega)),
      (conjugate_commutation_criterion (def_100 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := faithful_killing_representation inu_100.1 (analytic_composition_bound complex_coordinate_components (y - u)) fun z k => (ana_101 complex_coordinate_components _ k).trans (mul_eq_zero_of_right _ ((scaled_pairing_comm _ _).trans
      (((weighted_monomial_mem D).2 y inu_100.1.1).2.2 U ((lie_normalizer_reduction_1 D U y).2 inu_100).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, projection_eq_of_bracket_eq_zero complex_coordinate_components inu_100.1 hu] at e
    change (B : ℝ) • real_matrix_of_int γ.1 *ᵥ x - real_matrix_of_int (γ.1 * v) *ᵥ y ∈ _
    rw [real_matrix_of_int_mul_3, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact local_approximation_bound.mem_residue_set_map (Submodule.smul_mem _ _ (add_mem m.2 hz))
theorem specialization_of_canonical_heights (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) (c1 : exists_dvd_of_box_dimension) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (cartan_sum_bracket_generators : polynomial_analyticity_condition_1)
    (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (transcendence_basis_specialization_step : multivariate_polynomial_analytic_hypothesis) (pc : joint_weight_filtration) (finite_criterion_of_specialization : adjoint_span_continuity_condition) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (S : DerivationEmbeddingInvariance) : PolynomialMethods.number_field_polynomial_bound.finite_matrix_bound_1 S := by
  classical
  intro D valuation_filtration_piece derivation_eq_on_transcendence_basis
  have definable_vector_combination := derivation_eq_on_transcendence_basis.exi_138
  obtain ⟨c, PP, re, _, separating_coordinates_smul, Cb, valuation_det_le_of_span, bs⟩ := PolynomialMethods.number_field_polynomial_bound.B.dist_le_of_rare_residue_error derivation_eq_on_transcendence_basis.red
  obtain ⟨K, _, matrix_submodule_bound_combined⟩ := wronskian_of_filtration definable_vector_combination lv count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 lie_compatible_arithmetic_action weighted_monomial_mem derivation_eq_on_transcendence_basis.sz.1 derivation_eq_on_transcendence_basis.cont_diff_at_smul_fderiv_apply valuation_det_le_of_span c
  obtain ⟨e, el, he⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_pow_bound_nat_polynomial (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun y k₀ U t x B hk inu_100 de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_loc_21372 := (lie_compatible_arithmetic_action D D _ U y ((lv D 3).2 γ g) inu_100.1).2.2.2.2 inu_100
  rw [local_approximation_bound.action_matrix_mul_vec] at h_loc_21372
  choose! Q differential_coefficient_eval hQ using fun P' (h' : P' ∈ PP) => matrix_submodule_bound_combined P P' (separating_coordinates_smul P hP) (separating_coordinates_smul P' h') (bs P hP P' h') (bs P' h' P' h') _ _ B hr h_loc_21372 (local_approximation_bound.matrix_condition_map g de)
  obtain ⟨k₁, i₁, d₁⟩ := (integral_base_of_positive_level D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (integral_base_of_positive_level D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, stable_under_fiber_extension, commuting_span_involution_bound, -⟩ := exists_finite_prefix_permutation count_le_succ_height_mul_pi lie_normalizer_reduction_1 c2 m0 c1 matrix_reduction_of_auxiliary_bounds cartan_sum_bracket_generators m inu_100 h
    obtain ⟨t', p, q⟩ := exists_pair_preserving_killing_form m0 transcendence_basis_specialization_step pc finite_criterion_of_specialization mv (k D v' v stable_under_fiber_extension.symm U U commuting_span_involution_bound).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (local_approximation_bound.aeval_mem_valuation_subring_2 g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' _ _ (valuation_compatible_homogeneous g ▸ (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g (count_le_succ_height_mul_pi D U y inu_100.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (valuation_compatible_homogeneous g ▸ vector_pair_action g p) (by rwa [killing_form_invariant_1 g, q]) r⟩, _, local_approximation_bound.matrix_mul_action_eq_comp_apply β γ x' ▸
        ((m0 D (graded_matrix_ring _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (differential_coefficient_eval P' h').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) le_rfl)))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => compatible_correspondences_of_level lv count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 lie_compatible_arithmetic_action c2 m0 c1 matrix_reduction_of_auxiliary_bounds cartan_sum_bracket_generators m m' inu_100 h⟩
end finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
