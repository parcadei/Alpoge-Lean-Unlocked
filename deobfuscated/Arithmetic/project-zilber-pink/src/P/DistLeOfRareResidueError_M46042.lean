import P.ControlledHypersurfaceMorphism_M41017
import P.PrimeDegreeBoundsMapCastIntMatrix_M00925
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.fib_100.InvariantSubmodule
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.fib_100.bounded_integral_flat_relation
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat bilinear_form_eq_trace)
open SiegelGeometry (real_matrix_of_int)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 exi_114 exists_idempotent_of_prime_components count_1)
variable {D : IsHypersurfacePresentation}
theorem exists_bounded_homogeneous_metric {P : matrix_transformation_group D.n} {c : ℝ} {C : ℕ} (H : PolynomialMethods.number_field_polynomial_bound.scaled_matrix_action_1 D P c C) : ∀ U y N, D.CompatibleValuationFamily P c y → D.lie_subspace_compatible U y → D.subalgebra_compatibility U N →
    finite_index_span_condition U (C * N ^ 2) ∧ ∃ v, D.HomogeneousMetricData U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨pow_le_restrict_scalars ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
end finite_scale_index.fib_100.InvariantSubmodule
namespace finite_scale_index.fib_100.descends_to_subfield
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry (HomogeneousEliminationData)
theorem exists_uniform_integral_matrix_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {D : IsHypersurfacePresentation} (sz : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D valuation_filtration_piece) (t : complex_coordinate_condition D.n ℤ) (ht : ∀ i, |t i| ≤ valuation_filtration_piece) : ∃ B ≤ PolynomialMethods.A 9 valuation_filtration_piece, ∀ (v : transform_compatible D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |killing_pairing_ne_zero D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (scaled_mul_mem_filtration D.L ℤ i j))
  have := sz.1
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  have : T ≤ PolynomialMethods.A 1 valuation_filtration_piece := (Int.ofNat_le.1 (hT.symm.trans_le (PolynomialMethods.number_field_polynomial_bound.sum_infinite_log_nat_cast ht))).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  have : K ≤ PolynomialMethods.A 6 valuation_filtration_piece := (Int.ofNat_le.1 (hK.symm.trans_le ((Finset.sum_le_sum fun i _ => le_abs_self _).trans (PolynomialMethods.number_field_polynomial_bound.sum_infinite_log_nat_cast fun i =>
    (abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)).trans_le (PolynomialMethods.number_field_polynomial_bound.sum_infinite_log_nat_cast (PolynomialMethods.number_field_polynomial_bound.abs_lie_matrix_entry_le sz i)))))).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  refine ⟨T ^ 2 * K, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ abs_dot_product_le_1 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(scaled_mul_mem_filtration D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (abs_dot_product_le_1 w _ a)
  refine (abs_dot_product_le_1 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
end finite_scale_index.fib_100.descends_to_subfield
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 SiegelGeometry.scalar_extension_condition_1
open Top (CommonFormallyEtaleHypersurfaceChart hypersurface_root_condition)
theorem prime_matrix_relation {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (t1 : adjoint_mem_and_neg_eigenvalue) {D : IsHypersurfacePresentation} (derivation_eq_on_transcendence_basis : PolynomialMethods.number_field_polynomial_bound.ReductionBounds D valuation_filtration_piece) (p0 : PolynomialMethods.ArithmeticLinearRelations.prime_matrix_lifting_condition D valuation_filtration_piece) {P : matrix_transformation_group D.n} {c : ℝ}
    {C : ℕ} (_ : C ≤ valuation_filtration_piece) (separating_coordinates_smul : PolynomialMethods.number_field_polynomial_bound.scaled_matrix_action_1 D P c C) : ∃ k ≤ PolynomialMethods.A 40 valuation_filtration_piece, ∀ y U W (B : ℕ), 2 ≤ B → D.CompatibleValuationFamily P c y → y ∈ derivation_residue_set W → CommonFormallyEtaleHypersurfaceChart D W → U ≤ W → embedded_point_condition D U y → (∃ N ≤ B, D.subalgebra_compatibility (map_aeval_eq_zero_of_ker_le D U) N) →
      (∃ N ≤ B, D.subalgebra_compatibility W N) → ∃ t x, x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y ∧ x ∈ derivation_residue_set W ∧ BoundedCentralizerWitness D x U t (B ^ k) ∧ |fib_100.killing_pairing_ne_zero D t t| ≤ (B ^ k : ℕ) := by
  have hC := InvariantSubmodule.exists_bounded_homogeneous_metric separating_coordinates_smul
  obtain ⟨a, _, cont_diff_at_smul_fderiv_apply⟩ := derivation_eq_on_transcendence_basis.cont_diff_at_smul_fderiv_apply
  obtain ⟨t₀, t0, p0⟩ := p0
  obtain ⟨K, _, hK⟩ := descends_to_subfield.exists_uniform_integral_matrix_bound definable_vector_combination derivation_eq_on_transcendence_basis.sz 1 fun _ => Int.ofNat_le.2 (le_trans (by decide : 1 ≤ 65536) definable_vector_combination)
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have := derivation_eq_on_transcendence_basis.sz.1
  have : T ≤ PolynomialMethods.A 1 valuation_filtration_piece := (Int.ofNat_le.1 (hT.symm.trans_le (PolynomialMethods.number_field_polynomial_bound.sum_infinite_log_nat_cast t0))).trans (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) definable_vector_combination this le_rfl)
  have s2 : ∀ {A V X}, finite_index_span_condition A X → finite_index_span_condition V X → finite_index_span_condition (D.exists_common_valuation_denominator A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((cont_diff_at_smul_fderiv_apply _ _ (bounded_integral_flat_relation.mono
    ((cont_diff_at_smul_fderiv_apply _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (bounded_integral_flat_relation.mono h' le_add_self)).1
  obtain ⟨c₁, _, evr_100⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a) (b := PolynomialMethods.A 9 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  obtain ⟨c₂, _, blm_100⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁) (b := PolynomialMethods.A 18 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  obtain ⟨c₃, _, def_100⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a)) (b := PolynomialMethods.A 28 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  obtain ⟨k, _, par_102⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B) (b := PolynomialMethods.A 40 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  refine ⟨k, ‹_›, fun y U W B b r m f l ex ⟨N, n1, power_growth_estimate_of_le_pow⟩ ⟨N', polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ => ?_⟩
  have def_101 := lie_compatible_of_small_range (U := W) ⟨r.1, f.1, m⟩
  have ist_100 := (count_le_succ_height_mul_pi D U y ex.1.1).2.2.2.1
  have matrix_criterion_of_valuation_reduction := lie_subspace_compatible_inf ist_100 def_101
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have mul_vec_eq_zero_of_det_ne_zero : finite_index_span_condition (D.exists_common_valuation_denominator U ⊓ W) (B ^ c₁) := bounded_integral_flat_relation.mono (ad_vanishes_on_chart (U := U) ▸ s2 (bounded_integral_flat_relation.mono (hC _ y N r (lie_compatible_chart ex.1.1) power_growth_estimate_of_le_pow).1 (sq n1))
    (bounded_integral_flat_relation.mono (hC _ y N' r def_101 eight_mul_sq_le_add_three_cube).1 (sq polynomial_bound_by_sixth_power))) (evr_100 B b)
  obtain ⟨M, m1, dot_product_singleton_words⟩ := (cont_diff_at_smul_fderiv_apply _ _ mul_vec_eq_zero_of_det_ne_zero).1 y matrix_criterion_of_valuation_reduction
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r matrix_criterion_of_valuation_reduction dot_product_singleton_words
  obtain ⟨x, x1, deformed_anticommutator⟩ := t1 D t₀ _ y M v p0 matrix_criterion_of_valuation_reduction v1
  have determinant_product_equations_of_pos : finite_index_span_condition (.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (descends_to_subfield.abs_dot_product_le_1 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (blm_100 B b)))⟩)
  have h1 : ∀ a ∈ D.exists_common_valuation_denominator (.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ t₀)}) ⊓ (D.exists_common_valuation_denominator U ⊓ W), centralizes_rational_vector D x a := fun a u => deformed_anticommutator.2 a u.2 (descends_to_subfield.mem_line_stabilizer_iff_adjoint_zero.1 u.1)
  obtain ⟨t, g1, g2, lift_compatibility_of_intertwining⟩ := adjoint_mul_vec_eq_zero x1.1 (s2 determinant_product_equations_of_pos (bounded_integral_flat_relation.mono mul_vec_eq_zero_of_det_ne_zero (le_add_self.trans (blm_100 B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (def_100 B b))
  have cubic_parameter_bound : x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y := ⟨x1.1, (derivation_residue_inf.le x1.2).1⟩
  have delta_le_initial_mul_pow_two : x ∈ derivation_residue_set W := sub_add_cancel x y ▸ add_mem (derivation_residue_inf.le x1.2).2 m
  have differential_criterion_of_chordal_bounds := MatrixNorm_1.mem_ad_kernel_of_centralizes (h1 _ g2)
  have al : ∀ {a b : complex_coordinate_condition D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 h)
  have level_subgroup_of_matrix_and_polynomial : scaled_matrix_product_expansion D U t ≤ D.exists_common_valuation_denominator (LinearMap.ker (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).mulVecLin) := (centralizer_le_chart_inf f (lie_compatible_of_small_range ⟨x1.1, f.1, delta_le_initial_mul_pow_two⟩)
    (lie_subspace_compatible_inf (lie_subspace_compatibility_transfer ist_100 cubic_parameter_bound) (lie_compatible_of_small_range ⟨x1.1, MatrixNorm_1.ad_kernel_is_subalgebra _, differential_criterion_of_chordal_bounds⟩)) (A := insert (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, mem_matrix_centralizer_iff.1 u.1⟩, fun k => ⟨mem_matrix_centralizer_iff.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (central_specialization_eq_zero fun a u => mem_matrix_centralizer_iff.2 fun d w => al
        (lift_compatibility_of_intertwining a ⟨descends_to_subfield.mem_line_stabilizer_iff_adjoint_zero.2 (al (lift_compatibility_of_intertwining _ ⟨descends_to_subfield.mem_line_stabilizer_iff_adjoint_zero.2 (ad_mul_vec_self_1 _), deformed_anticommutator.1⟩ (al (descends_to_subfield.mem_line_stabilizer_iff_adjoint_zero.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have polynomial_bound_of_joint_filtration : fib_100.ComplexVectorPairData D (D.exists_common_valuation_denominator U) t x := ⟨g2.2.1, fun a u w => mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span (level_subgroup_of_matrix_and_polynomial ⟨u, al w⟩)) x differential_criterion_of_chordal_bounds⟩
  have determinant_bounds_of_local_subgroups : ∀ a ∈ scaled_matrix_product_expansion D U t, ∀ b, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (mem_matrix_centralizer_iff.1 (level_subgroup_of_matrix_and_polynomial u) d w)
  have continuous_polynomial_of_lie_reduction := (frame_kernel_comparison_one cubic_parameter_bound).eventually_common_zero_condition ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at continuous_polynomial_of_lie_reduction
  have matrix_bound_of_auxiliary_estimates := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at matrix_bound_of_auxiliary_estimates
  exact ⟨t, x, cubic_parameter_bound, delta_le_initial_mul_pow_two, ⟨⟨continuous_polynomial_of_lie_reduction (scaled_expansion_ad_relation ((lie_normalizer_reduction_1 D U y).2 ex.1).2.1 ex.2.1 r.1 (lie_subspace_compatibility_transfer ist_100 cubic_parameter_bound) cubic_parameter_bound.2 polynomial_bound_of_joint_filtration determinant_bounds_of_local_subgroups), N, n1.trans
    (le_add_self.trans (par_102 B b)), power_growth_estimate_of_le_pow⟩, polynomial_bound_of_joint_filtration, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (par_102 B b))),
    determinant_bounds_of_local_subgroups⟩, matrix_bound_of_auxiliary_estimates.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (par_102 B b)))⟩
end finite_scale_index.indexed_polynomial_row.R
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E finite_scale_index.LT SiegelGeometry.scalar_extension_condition_1
open Top (hypersurface_root_condition)
open polynomial_differentiation_condition_1 (com_124 has_valuation_pullback_bounds)
variable {S : DerivationEmbeddingInvariance} {D D' D'' : IsHypersurfacePresentation}
theorem theta_orbit_separation_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (ty : linearized_chart_valuation_condition) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (t1 : adjoint_mem_and_neg_eigenvalue) (integral_base_of_positive_level : multivariate_polynomial_condition_29) {α : ThetaOrbitSeparation D D'} {𝒰 R₀}
    (specialize_integer_variables : PolynomialMethods.number_field_polynomial_bound.Con_100 S 𝒰 R₀ α) (lR : R₀ ≤ valuation_filtration_piece) (r1 : ∀ W ∈ 𝒰, ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.algebraic_matroid_rank_union_adjoin S D' W c) : ∃ c ≤ PolynomialMethods.A 60 valuation_filtration_piece,
      ∀ y k η U (Z B : ℕ), (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → embedded_point_condition D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.norm_kronecker_eq_mul 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → SubexponentialWeightedAction S U y 𝒰 (inv_height_bound_iff_mul_mem γ * α) B := by
  obtain ⟨⟨h, U₀, s, l, ⟨N₀, height_one_prime_weight, n0⟩, cl⟩, ⟨derivation_eq_on_transcendence_basis, p0⟩, ⟨c₁, l₁, hm⟩, c₄, l₄, exists_rational_intertwiner_of_weight_vanishing⟩ := specialize_integer_variables
  have := height_one_prime_weight.trans lR; have := l₁.trans lR; have := l₄.trans lR
  have a0 : ∀ y ∈ D.X, D'.SmallRangeSequence U₀ (exists_positive_trace_ratio α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, mem_real_span_of_rational_duals.2 fun φ => linear_map_comp_rat_mul_vec φ α y ▸ l _⟩
  obtain ⟨c₀, PP, ⟨-, pow_100⟩, -, separating_coordinates_smul⟩ := derivation_eq_on_transcendence_basis.red
  obtain ⟨c₂, _, r1⟩ : ∃ c₂ ≤ valuation_filtration_piece, ∀ W ∈ 𝒰, ∃ c' ≤ c₂, PolynomialMethods.NumberFieldPolynomials_5.algebraic_matroid_rank_union_adjoin S D' W c' := ⟨_, le_rfl, r1⟩
  have exists_factorial_unit_bound := fun P (m : P ∈ PP) => prime_matrix_relation derivation_eq_on_transcendence_basis.exi_138 count_le_succ_height_mul_pi lie_normalizer_reduction_1 t1 derivation_eq_on_transcendence_basis p0 le_rfl (separating_coordinates_smul P m).1
  generalize h3 : PolynomialMethods.A 40 R₀ = c₃ at exists_factorial_unit_bound
  replace h3 : c₃ ≤ PolynomialMethods.A 40 valuation_filtration_piece := h3.ge.trans ((ack_mono_right 6).iterate 40 lR)
  obtain ⟨e₁, _, evr_100⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2) (b := PolynomialMethods.A 9 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  obtain ⟨c, _, blm_100⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃) (b := PolynomialMethods.A 60 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  refine ⟨c, ‹_›, fun y k η U Z B ist_101 h1 ex z b => ?_⟩
  have eta_pos := h1.1
  have map_zeta_ratio_inv_action : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace evr_100 := evr_100 Z (by omega)
  replace blm_100 := (blm_100 Z (by omega)).trans b
  beta_reduce at evr_100 blm_100
  obtain ⟨k₁, -, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := hm y k η ist_101 h1
  replace shifted_commutator_sandwich_eq_zero := shifted_commutator_sandwich_eq_zero.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans map_zeta_ratio_inv_action))
  obtain ⟨γ, g1, P, g2, lift_compatibility_of_intertwining⟩ := pow_100 _ mul_106.1
  refine ⟨γ, g1, fun i => ?_⟩
  have weighted_projectors_mul_inverse := (((lv D' 3).1 γ).1 g1).1
  have h' := homogenize_mul_2 h ((lv D' 3).2 γ weighted_projectors_mul_inverse).2.2
  have i' : ∀ a ∈ U, (inv_height_bound_iff_mul_mem γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← matrix_mul_inv_and_inv_mul γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := frame_comparison_mul_vec (U := U) h' ist_101.1
  have e' := w.eventually_common_zero_condition ex i' ((Submodule.map_mono ex.2.1).trans (map_submodule_le_transformed h' ist_101.1))
  rw [show exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ * α) *ᵥ y = arithmeticAction_1 γ (W.aeval_eq_zero_iff_of_prime_relation α y) by rw [matrix_transform_mul_1, ← mulVec_mulVec, local_approximation_bound.action_matrix_mul_vec]; rfl] at w e'
  have o := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action weighted_projectors_mul_inverse (lie_compatible_of_small_range (a0 y ist_101.1))).1
  have m := local_approximation_bound.mem_residue_set_map (γ := γ) (a0 y ist_101.1).2.2
  have u := And.intro (modular_condition_map weighted_projectors_mul_inverse s o.2.1) (cl γ g1 o.2.1 (bounded_integral_flat_relation.mono (InvariantSubmodule.exists_bounded_homogeneous_metric (separating_coordinates_smul P g2).1 _ _ _ lift_compatibility_of_intertwining o (local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse n0)).1
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left height_one_prime_weight 2))))
  replace ad_mul_vec_eq_inclusion_mul_ad_mul_projection := arithmetic_point_action_1 g1 mul_106.1 lift_compatibility_of_intertwining.1 (norm_embedding_le_mul_height_of_ne_zero (η' := (Z ^ c₁ : ℕ)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace mul_106 := (integral_base_of_positive_level D' _ k₁ _ mul_106).1 γ g1
  obtain ⟨c', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := r1 _ u.2
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := definable_formula_exists_arrays _ m k₁ _ _ mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection e'
  replace power_growth_estimate_of_le_pow : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast power_growth_estimate_of_le_pow).trans
    ((pow_le_pow (by omega) (by omega) bracket_quadratic_form_le).trans ((le_self_add.trans le_self_add).trans evr_100))
  obtain ⟨c'', eva_104, definable_exists_finite_coefficient_data⟩ := exists_factorial_unit_bound P g2
  obtain ⟨t, x, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ := definable_exists_finite_coefficient_data _ (U.map (inv_height_bound_iff_mul_mem γ * α).mulVecLin) _ (Z ^ e₁) (by omega) lift_compatibility_of_intertwining m u.1.1 (box_parametrization_map fun a _ =>
    ⟨_, l a, mulVec_mulVec a (inv_height_bound_iff_mul_mem γ) α⟩) e' ⟨N, power_growth_estimate_of_le_pow, n1⟩ ⟨N₀, by omega, local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse n0⟩
  have normal_level_polynomial_bound := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) eva_104
  obtain ⟨k', -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, -⟩ := exists_rational_intertwiner_of_weight_vanishing _ k₁ _ _ t x _ mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection (ultrafilter_bounded_linearized_chart e'.1) (det_den_mul_1 n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (ad_vanishes_on_chart.symm ▸ x1) (ad_vanishes_on_chart.symm ▸ cubic_parameter_bound.block_perturbation_estimate.1) (delta_le_initial_mul_pow_two.trans (Int.ofNat_le.2 (normal_level_polynomial_bound.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have definable_determinant_product_equations : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) power_growth_estimate_of_le_pow
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans blm_100)
  have h_loc_15742 := normal_level_polynomial_bound.trans (le_add_self.trans blm_100)
  exact ⟨i', _, u.2, x, deformed_anticommutator, k', t, deriv_eq_sub_base_value, norm_embedding_le_mul_height_of_ne_zero tensor_valuation_bound le_rfl definable_determinant_product_equations, Nat.cast_le.1 (derivation_coordinate_eq_sum.trans definable_determinant_product_equations), ⟨⟨cubic_parameter_bound.eventually_common_zero_condition.1, cubic_parameter_bound.eventually_common_zero_condition.2.imp fun _ v =>
    ⟨v.1.trans h_loc_15742, v.2⟩⟩, cubic_parameter_bound.block_perturbation_estimate.1, fun j => (cubic_parameter_bound.block_perturbation_estimate.2.1 j).trans (Int.ofNat_le.2 h_loc_15742), cubic_parameter_bound.block_perturbation_estimate.2.2⟩,
    Matrix.one_mul (inv_height_bound_iff_mul_mem γ * α) ▸ w.comp (frame_kernel_comparison_one x1) fun a v => ⟨a, v, rfl⟩⟩
theorem polynomial_matrix_size_bound (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (m0 : integer_exponent_data) (k : K) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (canonical_height_estimate : even_theta_number_field_differential_condition) (pc : joint_weight_filtration) {𝒰 : Set _} {𝒰' : Set _} {c : ℕ}
    (pa : ∀ W ∈ 𝒰, ∀ W' ∈ 𝒰', ∃ c' ≤ c, PolynomialMethods.number_field_polynomial_bound.modular_divisibility_specialization S D' D'' W W' c') : ∃ h_le_2325 ≤ 4 * c, ∀ U y (α : ThetaOrbitSeparation D D')
      (α' : ThetaOrbitSeparation D D'') B e e' (ψ : fib_100.InvolutionPreservingRepresentation D''.n D'.n ℂ), 2 ≤ B → D.lie_subspace_compatible U y → SubexponentialWeightedAction S U y 𝒰 α B → SubexponentialWeightedAction S U y 𝒰' α' B →
      AuxiliaryHypotheses D'.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D' (U.map α.mulVecLin))) e → AuxiliaryHypotheses D''.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ψ *ᵥ com_124 α *ᵥ a = (e' * com_124 α') *ᵥ a) → representation_bound (B ^ h_le_2325) ψ := by
  refine ⟨4 * c, le_rfl, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩
    ⟨i', W', w', x', m', k₂, _, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa W w W' w'
  obtain ⟨β, d1, d2⟩ := iterate_two_pow_le_ack.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have analytic_complexity_bound := d2.comp auxiliary_height_bound (box_parametrization_map fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := evr_100.2.1
  obtain ⟨N, ⟨n1, j, power_growth_estimate_of_le_pow⟩, polynomial_bound_by_sixth_power⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (valuation_le_one_of_aut a1 le_sup_left inferInstance)
    (norm_embedding_le_mul_height_of_ne_zero a2 le_sup_left le_rfl) (valuation_le_one_of_aut evr_100 le_sup_right inferInstance) (norm_embedding_le_mul_height_of_ne_zero blm_100 le_sup_right le_rfl) le_one_sub_inv_mul par_102.eventually_common_zero_condition.1 par_102.eventually_common_zero_condition.2
    ⟨⟨matrix_condition_iff_auxiliary.2 h, matrix_condition_iff_auxiliary.2 h'⟩, ⟨le_antisymm (box_parametrization_map (box_parametrization_map fun a u => ⟨a, u, (d3 a u).symm⟩)) (box_parametrization_map fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨box_parametrization_map (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (analytic_complexity_bound.2 a u).1⟩⟩, p1, fun a u => (mul_vec_eq_on_span (B := e' * com_124 (α' * β))
          (box_parametrization_map fun a u => by rw [← mulVec_mulVec, complexify_quadratic_matrix_mul_vec, d3 a u, mulVecLin_apply, ← complexify_quadratic_matrix_mul_vec, ← complexify_quadratic_matrix_mul_vec, p2 _ (ex_mem_closed_unit_ball u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => galois_compatibility_of_anticommutation map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds canonical_height_estimate pc ⟨le_one_sub_inv_mul.eventually_common_zero_condition.1.1, analytic_complexity_bound⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 def_100)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast polynomial_bound_by_sixth_power).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using power_growth_estimate_of_le_pow i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
end finite_scale_index.indexed_polynomial_row.R
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E finite_scale_index.LT SiegelGeometry.scalar_extension_condition_1
open polynomial_differentiation_condition_1 (com_124)
theorem exists_quadratic_representation_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {m n : ℕ} {β : fib_100.InvolutionPreservingRepresentation m n ℚ} (h : PolynomialMethods.IteratedIdealBounds valuation_filtration_piece β) : ∃ B ≤ PolynomialMethods.A 1 valuation_filtration_piece, representation_bound B (com_124 β) :=
  ⟨_, PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero (j := 0) definable_vector_combination le_rfl, _, valuation_filtration_piece.factorial_pos, le_rfl, fun i j =>
    (PolynomialMethods.K.box_parametrization_principle.arithmetic_valuation_condition_holds valuation_filtration_piece _ (PolynomialMethods.K.ValuedSubfields_1.dependent_map (Rat.castHom ℂ) (h i j))).2.2.2.2.1⟩
theorem exists_inverse_killing_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {D : IsHypersurfacePresentation} (h : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D valuation_filtration_piece) : ∃ B ≤ PolynomialMethods.A 6 valuation_filtration_piece, representation_bound B (com_124 (scaled_mul_mem_filtration D.L ℚ)⁻¹) := by
  refine ⟨_, (one_mul _).trans_le (PolynomialMethods.NumberFieldPolynomials_5.abs_det_le_of_expression_bound definable_vector_combination h), (representation_bound_int_cast ((scaled_mul_mem_filtration D.L ℤ).det.sign • (scaled_mul_mem_filtration D.L ℤ).adjugate)).hol_100 (b := 1) (PolynomialMethods.NumberFieldPolynomials_5.killing_det_nat_abs_pos D) ?_⟩
  have e : scaled_mul_mem_filtration D.L ℂ * ((scaled_mul_mem_filtration D.L ℤ).det.sign • (scaled_mul_mem_filtration D.L ℤ).adjugate).map Int.cast = ((scaled_mul_mem_filtration D.L ℤ).det.natAbs : ℂ) • 1 := by
    refine (Matrix.map_mul (L := scaled_mul_mem_filtration D.L ℤ) (f := Int.castRingHom ℂ)).symm.trans ?_
    rw [mul_smul_comm, mul_adjugate, smul_smul, Int.sign_mul_self_eq_natAbs]
    generalize (scaled_mul_mem_filtration D.L ℤ).det.natAbs = a
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Nat.cast_one, one_smul, ← Matrix.mul_one (com_124 _), ← mul_smul_comm, ← e, ← Matrix.mul_assoc, mul_eq_one_comm.1 (mul_complexified_inverse D),
    Matrix.one_mul]
theorem _root_.PolynomialMethods.number_field_polynomial_bound.dist_le_of_rare_residue_error (ty : linearized_chart_valuation_condition) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (m0 : integer_exponent_data) (k : K)
    (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (canonical_height_estimate : even_theta_number_field_differential_condition) (pc : joint_weight_filtration) (sp : tagged_matrix_inverse_separation_condition) (t1 : adjoint_mem_and_neg_eigenvalue) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (S : DerivationEmbeddingInvariance) : PolynomialMethods.number_field_polynomial_bound.matrix_norm_bound_of_finite_decomposition S := fun D R₀ valuation_filtration_piece ι _ E α β 𝒰 exi_122 lR ln lc a0 a2 => by
  have definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece := exi_122.trans lR
  have := ln.trans lR; have := lc.trans lR
  have m : ∀ j, PolynomialMethods.A j R₀ ≤ PolynomialMethods.A j valuation_filtration_piece := fun j => (ack_mono_right 6).iterate j lR
  have a1 := fun j => (a0 j).1.hom
  choose c₁ l1 triple_sub_one_mul_eq_zero using fun j => theta_orbit_separation_bound definable_vector_combination ty lv count_le_succ_height_mul_pi lie_normalizer_reduction_1 lie_compatible_arithmetic_action t1 integral_base_of_positive_level (a0 j).1 lR fun W w => ((a0 j).2.2 W w).1
  choose c₂ exists_square_decomposition_of_quartic u4 using fun p : ι × ι => polynomial_matrix_size_bound (D := D) map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds canonical_height_estimate pc fun W w => ((a0 p.1).2.2 W w).2 p.2
  choose c₃ exi_119 h_loc_20248 using fun j => exists_quadratic_representation_bound exi_122 (a0 j).2.1
  choose c₄ exists_affine_fourth_power_repr h_loc_7277 using fun j => exists_inverse_killing_bound exi_122 (a0 j).1.derivation_eq_on_transcendence_basis.1.sz
  obtain ⟨n, _, hn⟩ : ∃ n ≤ PolynomialMethods.A 65 valuation_filtration_piece, ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := ⟨_, le_rfl, fun j j' => by
    have := l1 j; have := (exists_square_decomposition_of_quartic (j, j')).trans (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) le_rfl); have := (exi_119 j).trans (m _); have := (exists_affine_fourth_power_repr j).trans (m _)
    have := (a0 j).1.derivation_eq_on_transcendence_basis.1.sz.1.trans lR
    exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination⟩
  obtain ⟨e, _, evr_100⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun Z => (Z ^ (n + 1)) ^ n + n) (b := PolynomialMethods.A 70 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  obtain ⟨c, _, blm_100⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n) (b := PolynomialMethods.A 85 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  refine ⟨2 * (c * D.n), by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun y k η U i h ex => ?_⟩
  have deformed_anticommutator : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans deformed_anticommutator)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (deformed_anticommutator.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have exi_136 : ∀ U, embedded_point_condition D U y → FiniteEvaluationScheme D y U → ∃ N ≤ Z ^ c, D.subalgebra_compatibility U N := fun U ex m => by
    choose γ g1 g2 using fun j => triple_sub_one_mul_eq_zero j y k η U Z (Z ^ (n + 1)) i h ex map_zeta_ratio_inv_action (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have lift_compatibility_of_intertwining : ∀ j, (¬ ∀ a ∈ U, (inv_height_bound_iff_mul_mem (γ j) * α j) *ᵥ a = 0) → SubexponentialWeightedAction S U y (𝒰 j) (inv_height_bound_iff_mul_mem (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((eval_zero_or_eventually_ne_zero count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have level_subgroup_of_matrix_and_polynomial : n ≤ Z ^ e := le_add_self.trans (evr_100 Z determinant_product_equations_of_fintype)
    refine (subalgebra_compatible_of_orthogonal ex.1.1 (invariant_lie_subalgebra_of_derivation ex.1.1 ((lie_normalizer_reduction_1 D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (exists_uniform_representation_bounds lie_normalizer_reduction_1 (n := n) (B := Z ^ e)
      (α := fun j => inv_height_bound_iff_mul_mem (γ j) * α j) (β := fun j => β j * inv_height_bound_iff_mul_mem (γ j)⁻¹) ex.1 (fun j => ⟨homogenize_mul_2 (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (h_loc_7277 j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, matrix_mul_inv_and_inv_mul] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (determinant_product_equations_of_fintype.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (lift_compatibility_of_intertwining j d) (lift_compatibility_of_intertwining j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (evr_100 Z determinant_product_equations_of_fintype)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (blm_100 Z determinant_product_equations_of_fintype), u.2⟩
    rw [of_real_matrix_mul_1, show com_124 (inv_height_bound_iff_mul_mem (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((h_loc_20248 j).mul (representation_bound_int_cast _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.subalgebra_compatibility U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, aeval_complex_zero_iff ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, integer_height_one_prime⟩ := split count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 ex.1 ex.2.1 d
    obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := exi_136 V (integral_lift_estimate ex v1.1.1 le_sup_left) v1
    obtain ⟨N', polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := ih V' integer_height_one_prime (integral_lift_estimate ex v2 integer_height_one_prime.le)
    exact ⟨N' * N, (Nat.mul_le_mul polynomial_bound_by_sixth_power n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt integer_height_one_prime)),
      subalgebra_compatibility_sup_1 (det_den_mul_1 power_growth_estimate_of_le_pow eight_mul_sq_le_add_three_cube.1) (mul_comm N N' ▸ det_den_mul_1 eight_mul_sq_le_add_three_cube power_growth_estimate_of_le_pow.1) ((lie_normalizer_reduction_1 D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, power_growth_estimate_of_le_pow, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg unit_equation_ratio_height_le _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)
end finite_scale_index.indexed_polynomial_row.R
