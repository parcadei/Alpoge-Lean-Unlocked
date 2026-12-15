import P.ExistsLocalAnalyticTest_M73067
import P.HomogeneousQuotientSpanEqIff_M98873
import P.ProjectionEqOfBracketEqZero_M34072
import P.CoordinateEqZeroOfSingleMemSpan_M10160

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
open Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.bounded_integral_flat_relation finite_scale_index.fib_100.InvariantSubmodule finite_scale_index.fib_100.descends_to_subfield
open SiegelGeometry (real_matrix_of_int)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 count_1)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : IsHypersurfacePresentation} {U V : RootCorootAxioms D.n} {x x' y : complex_coordinate_condition D.n ℝ} {t : complex_coordinate_condition D.n ℤ} {γ : matrix_transformation_group D.n} {PeriodGrowthBounds : D.LevelIndexedCoordinateFamily} {σ : ℂ ≃+* ℂ} {u v : ℕ → transform_compatible D.n ℤ}

theorem chart_fiber_eq (h : x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y) : D.analytic_sequence_of_auxiliary_hypotheses V x = D.analytic_sequence_of_auxiliary_hypotheses V y := by
  exact Set.ext fun z => and_congr_right' ⟨fun a => sub_add_sub_cancel z x y ▸ add_mem a h.2,
    fun a => sub_sub_sub_cancel_right z x y ▸ sub_mem a h.2⟩
theorem valuation_compatible_homogeneous (h : real_matrix_condition D.L D.y₀ γ) : (D.exists_common_valuation_denominator U).map (inv_height_bound_iff_mul_mem γ).mulVecLin = D.exists_common_valuation_denominator (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) := by
  have i : ∀ a, exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ a = 0 ↔ a = 0 := fun a => ⟨fun e => by
    rw [← one_mulVec a, ← (lift_mul_inv_and_inv_mul γ).2, ← mulVec_mulVec, e, mulVec_zero], fun e => by rw [e, mulVec_zero]⟩
  have k : ∀ z, exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ z ∈ D.exists_common_valuation_denominator (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) ↔ z ∈ D.exists_common_valuation_denominator U := fun z => by
    rw [mem_matrix_centralizer_iff, mem_matrix_centralizer_iff]
    exact Set.forall_mem_image.trans (forall₂_congr fun a _ => (congrArg (· = 0) (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul h) a z)).to_iff.symm.trans (i _))
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun z m => (k z).2 m) fun z m => ?_
  have e : exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ exists_congruent_lift_of_small_coordinates ℚ γ⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec]
  exact ⟨_, (k _).1 (e.symm ▸ m), e⟩
theorem derivation_space_le (h : V ≤ D.exists_common_valuation_denominator U) : U ≤ D.exists_common_valuation_denominator V := by
  exact fun a m => mem_matrix_centralizer_iff.2 fun b k => by rw [ad_mul_vec_eq_neg_swap, mem_matrix_centralizer_iff.1 (h k) a m, neg_zero]
theorem sta_101 (h : x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y) : ∀ w ∈ derivation_residue_set U, ad D.L ℝ x *ᵥ w = ad D.L ℝ y *ᵥ w := by
  intro w m
  rw [← sub_eq_zero, ← sub_mulVec, ← ad_sub_1, ad_mul_vec_eq_neg_swap, mem_centralizer_iff_ad_mul_vec_eq_zero.1 h.2 w m, neg_zero]
theorem eq_zero_of_mem_kernel (inu_100 : D.ultrafilter_bounded U y) (h : x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y) : D.ultrafilter_bounded U x := by
  exact ⟨⟨h.1, inu_100.1.2.1, fun a m => sta_101 h _ (rational_cast_mem_real_span m) ▸ inu_100.1.2.2 a m⟩, fun W s l => inu_100.2 W s fun w m => l ⟨m.1,
    -(ad D.L ℝ y *ᵥ w), by rw [mulVecLin_apply, mulVec_neg, sta_101 h _ (ad_mem_of_mem_derivation_residue inu_100.1.2.2 w m.1), ad_sq_eq_neg inu_100.1.1 m.2, neg_neg]⟩⟩
theorem killing_form_invariant_1 (g : real_matrix_condition D.L D.y₀ γ) : killing_pairing_ne_zero D (γ.1 *ᵥ t) (γ.1 *ᵥ t) = killing_pairing_ne_zero D t t := by
  conv_rhs => rw [killing_pairing_ne_zero, ← transpose_mul_form_mul_eq_1 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem series_evaluation_transform_bound (separating_coordinates_smul : unlikely_intersection_height_bound) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (bs : series_evaluation_algebra)
    (P P' : matrix_transformation_group D.n) {c : ℝ} (hc : 0 < c) : ∃ k : ℕ, ∀ y U (B : ℕ), D.CompatibleValuationFamily P c y → D.ultrafilter_bounded U y → D.subalgebra_compatibility U B →
    ∃ S : Finset (complex_coordinate_condition D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y, ∀ γ ∈ D.norm_kronecker_eq_mul 3, fib_100.ComplexVectorPairData D (D.exists_common_valuation_denominator U) t x →
      |killing_pairing_ne_zero D t t| ≤ B → D.CompatibleValuationFamily P' c (arithmeticAction_1 γ x) → arithmeticAction_1 γ x ∈ S := by
  obtain ⟨a, ha⟩ := cont_diff_at_smul_fderiv_apply D
  obtain ⟨C1, h1⟩ := exists_quadratic_lattice_bound separating_coordinates_smul P hc
  obtain ⟨card_common_zeros_le_of_not_dvd, h2⟩ := exists_quadratic_lattice_bound separating_coordinates_smul P' hc
  obtain ⟨vanishing_of_many_curve_points_2, h3⟩ := bs D P P' c hc
  obtain ⟨exists_small_kernel_vector_3, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := exists_simple_lie_algebra_realization ((2 * (C card_common_zeros_le_of_not_dvd * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈exists_small_kernel_vector_3⌉₊ * (.X + 1) + C ⌈vanishing_of_many_curve_points_2⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U B r inu_100 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, option_equiv_left_rename_some, -⟩ := count_le_succ_height_mul_pi D U y inu_100.1
  obtain ⟨s, v, complex_coordinate_components, -⟩ := h1 U y B r inu_100.1 d
  obtain ⟨N, nb, derivation_eq_on_transcendence_basis⟩ := (ha (D.exists_common_valuation_denominator U) _ ((ha U _ s).2 ⊥ (show (⊥ : RootCorootAxioms D.n) ≤ _ from bot_le)).2).1 y option_equiv_left_rename_some
  obtain ⟨S, S1, paired_coordinate_locus_1⟩ := count_1 (card_common_zeros_le_of_not_dvd * N ^ 2 + ⌈exists_small_kernel_vector_3⌉₊ * (B + 1) + ⌈vanishing_of_many_curve_points_2⌉₊ * (D.n * B ^ 2 + 1))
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

theorem exists_pair_preserving_killing_form (m0 : integer_exponent_data) (transcendence_basis_specialization_step : multivariate_polynomial_analytic_hypothesis) (pc : joint_weight_filtration) (finite_criterion_of_specialization : adjoint_span_continuity_condition) (mv : PeriodGrowthBounds.GaloisLevelCompatibility σ x x' v) (commuting_span_involution_bound : FinitePrefixPermutation v V V) (p : fib_100.ComplexVectorPairData D V t x) :
    ∃ t', fib_100.ComplexVectorPairData D V t' x' ∧ killing_pairing_ne_zero D t' t' = killing_pairing_ne_zero D t t := by
  have hx := (PeriodGrowthBounds.wf _ _ _ _ mv).2.1
  obtain ⟨v', stable_under_fiber_extension, -⟩ := (m0 D (graded_matrix_ring PeriodGrowthBounds) σ x x' v mv).1
  obtain ⟨l1, exists_square_decomposition_of_quartic, -⟩ := transcendence_basis_specialization_step D v v' stable_under_fiber_extension
  have hd := fun a h => finite_criterion_of_specialization D (graded_matrix_ring PeriodGrowthBounds) σ x x' v a (pc D D PeriodGrowthBounds PeriodGrowthBounds) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (ad_mul_vec_self_1 _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', ⟨(l1 _ _ lt).2.2.2.1 V V commuting_span_involution_bound p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : FinitePrefixPermutation v (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t}) (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t'}) := exists_square_decomposition_of_quartic _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (lie_congruences_symm stable_under_fiber_extension) _ _ ((k D v' v (lie_congruences_symm stable_under_fiber_extension) V V ((k D v v' stable_under_fiber_extension V V commuting_span_involution_bound).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' stable_under_fiber_extension _ _ d1).2.2.2.1).1).1
    have d3 : FinitePrefixPermutation v (V ⊓ D.exists_common_valuation_denominator (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t})) (V ⊓ D.exists_common_valuation_denominator (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t'}) ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule x')) :=
      exists_square_decomposition_of_quartic _ _ fun b hb => by
        have e := mem_line_stabilizer_iff_adjoint_zero.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 V V commuting_span_involution_bound hb.1, mem_line_stabilizer_iff_adjoint_zero.2 ?_⟩, (mem_iff_centralizes hx).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have analytic_complexity_bound := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' stable_under_fiber_extension _ _ d3).1)
    exact (mem_iff_centralizes hx).1 (analytic_complexity_bound.ge ⟨ha, mem_line_stabilizer_iff_adjoint_zero.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [killing_pairing_int_cast, killing_pairing_int_cast] at this
    exact_mod_cast this.symm

variable (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) (c1 : exists_dvd_of_box_dimension) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (cartan_sum_bracket_generators : polynomial_analyticity_condition_1)
include count_le_succ_height_mul_pi lie_normalizer_reduction_1 c2 m0 c1 matrix_reduction_of_auxiliary_bounds cartan_sum_bracket_generators
theorem exists_finite_prefix_permutation (m : PeriodGrowthBounds.GaloisLevelCompatibility σ y y u) (inu_100 : D.ultrafilter_bounded U y) (h : x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y) : ∃ x' ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y, ∃ v v',
    PeriodGrowthBounds.GaloisLevelCompatibility σ x x' v ∧ CompatibleLieCongruences D v v' ∧ FinitePrefixPermutation v' U U ∧ ∀ w ∈ variable_degree_and_coeff_le U, rational_matrix_bound_base v *ᵥ w = rational_matrix_bound_base u *ᵥ w := by
  obtain ⟨W, le, exists_ring_maps_with_nilpotent_images, e⟩ := (lie_normalizer_reduction_1 D _ y).1 (count_le_succ_height_mul_pi D U y inu_100.1).2.2.2.1
  obtain ⟨W', -, a1, a2, -, a3⟩ := matrix_reduction_of_auxiliary_bounds D (graded_matrix_ring PeriodGrowthBounds) σ y y u W (c1 D PeriodGrowthBounds) m exists_ring_maps_with_nilpotent_images
  obtain ⟨u', mem_weight_of_fixed_of_mem_weight, -⟩ := (m0 D (graded_matrix_ring PeriodGrowthBounds) σ y y u m).1
  obtain rfl : W = W' := by
    have b := (k D u u' mem_weight_of_fixed_of_mem_weight _ _ ((k D u u' mem_weight_of_fixed_of_mem_weight W W' a1).2.1 W W (cartan_sum_bracket_generators D PeriodGrowthBounds σ y u W m exists_ring_maps_with_nilpotent_images)).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x', hx, v, mv, le_one_sub_inv_mul⟩ := a3 x (e.ge h)
  obtain ⟨v', stable_under_fiber_extension, -⟩ := (m0 D (graded_matrix_ring PeriodGrowthBounds) σ x x' v mv).1
  have eventually_one_le_weighted_norm_sq := cartan_sum_bracket_generators D PeriodGrowthBounds σ y u U m inu_100
  have z : ∀ w ∈ variable_degree_and_coeff_le U, rational_matrix_bound_base v *ᵥ w = rational_matrix_bound_base u *ᵥ w := fun w s => by
    rw [← sub_eq_zero, ← sub_mulVec, ← matrix_bound_map_sub]
    refine mul_le' (W := ⊥) (fun a ha => (adjoint_residue_eq_zero (stable_under_fiber_extension.c.fg_adjoin_and_is_transcendence_basis mem_weight_of_fixed_of_mem_weight.c)).1 fun N p i => ?_) w s
    obtain ⟨γ, hγ, e1, e2⟩ := le_one_sub_inv_mul N p
    obtain ⟨b, hb, spe_100⟩ := eventually_one_le_weighted_norm_sq N p a ha
    rw [show (v N - u N) *ᵥ a = v N *ᵥ a - (γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) - (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, integer_matrix_map_injective ((fib_100.int_mul_vec_cast_rat γ.1 b).trans ((c2 D W y γ hγ exists_ring_maps_with_nilpotent_images e1).2 _ (derivation_space_le le hb)))]; abel]
    exact dvd_sub (dvd_add (dvd_mul_vec_sub_1 e2 a i) (by
      rw [mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (spe_100 j).mul_left _)) (spe_100 i)
  exact ⟨x', e.le hx, v, v', mv, stable_under_fiber_extension, ((k D v v' stable_under_fiber_extension U U ((prefix_permutation_iff stable_under_fiber_extension.c).2 fun w s =>
    z w s ▸ (prefix_permutation_iff mem_weight_of_fixed_of_mem_weight.c).1 eventually_one_le_weighted_norm_sq w s)).2.2.2.2 le_rfl).1, z⟩
include lv polynomial_continuity_2 lie_compatible_arithmetic_action
theorem compatible_correspondences_of_level (m : PeriodGrowthBounds.GaloisLevelCompatibility σ y y u) (m' : PeriodGrowthBounds.GaloisLevelCompatibility σ x x v) (inu_100 : D.ultrafilter_bounded U y) (h : x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y) :
    ∀ N : ℕ, 0 < N → ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - v N) *ᵥ a) i := by
  obtain ⟨x', hx, w, w', monodromy_sup, ww, bounded_weighted_family_estimate, z⟩ := exists_finite_prefix_permutation count_le_succ_height_mul_pi lie_normalizer_reduction_1 c2 m0 c1 matrix_reduction_of_auxiliary_bounds cartan_sum_bracket_generators m inu_100 h
  obtain ⟨β, hβ, e, s⟩ := (m0 D (graded_matrix_ring PeriodGrowthBounds) σ x x' w monodromy_sup).2.1 1 (one_mem _) x v ((local_approximation_bound.one_matrix_action x).symm ▸ m')
  have eventually_one_le_weighted_norm_sq : representation_sequence_condition u := (PeriodGrowthBounds.wf _ _ _ _ m).2.2.2.1
  have commuting_span_involution_bound : representation_sequence_condition v := (PeriodGrowthBounds.wf _ _ _ _ m').2.2.2.1
  replace s : rational_matrix_bound_base v = map_mod_principal (inv_height_bound_iff_mul_mem β) * rational_matrix_bound_base w := (map_ad_mul_transform (by simpa only [Units.val_one, mul_one] using s)).trans
    ((surjective_intertwiner_comp_automorphism _ _).trans (congrArg (· * _) (parabolic_lie_automorphism_transform _)))
  have g := (((lv D 3).1 β).1 hβ).1
  have option_equiv_left_rename_some := (count_le_succ_height_mul_pi D U y inu_100.1).2.2.2.1
  have b : U.map (inv_height_bound_iff_mul_mem β).mulVecLin = U := Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun a ha => by
    have := (prefix_permutation_iff commuting_span_involution_bound).1 (cartan_sum_bracket_generators D PeriodGrowthBounds σ x v U m' (eq_zero_of_mem_kernel inu_100 h)) _ ((prefix_permutation_iff ww.symm.c).1 bounded_weighted_family_estimate _ (mem_scalar_extension_iff.2 ha))
    rwa [s, ← mulVec_mulVec, ww.exists_uniform_adjoint_residual_bound, skew_adjoint_equivariant, mem_scalar_extension_iff] at this) (Submodule.equivMapOfInjective _
      (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (lift_mul_inv_and_inv_mul β).1)) U).finrank_eq.le
  obtain ⟨W, le, exists_ring_maps_with_nilpotent_images, e'⟩ := (lie_normalizer_reduction_1 D _ y).1 option_equiv_left_rename_some
  have f := (c2 D W y β hβ exists_ring_maps_with_nilpotent_images (by
    rw [e', ← chart_fiber_eq hx, (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g ((polynomial_continuity_2 D _ y option_equiv_left_rename_some).1 x' hx).1).2.1, valuation_compatible_homogeneous g, b, ← e, chart_fiber_eq h, chart_fiber_eq hx])).2
  refine fun N p a ha => (adjoint_residue_eq_zero (eventually_one_le_weighted_norm_sq.fg_adjoin_and_is_transcendence_basis commuting_span_involution_bound)).2 ?_ N p
  rw [matrix_bound_map_sub, sub_mulVec, s, ← mulVec_mulVec, z _ (mem_scalar_extension_iff.2 ha), sub_eq_zero]
  exact coefficient_property_of_finite_expansion fun φ => ((map_mul_vec_eq_mul_vec_map φ _ _).trans (f _ (derivation_space_le le ((prefix_permutation_iff eventually_one_le_weighted_norm_sq).1 (cartan_sum_bracket_generators D PeriodGrowthBounds σ y u U m inu_100) _ (mem_scalar_extension_iff.2 ha) φ)))).symm

theorem even_theta_matrix_condition_1 (re : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (bs : series_evaluation_algebra) (transcendence_basis_specialization_step : multivariate_polynomial_analytic_hypothesis) (pc : joint_weight_filtration) (finite_criterion_of_specialization : adjoint_span_continuity_condition) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (S : DerivationEmbeddingInvariance) :
    finite_matrix_bound_1 S := by
  classical
  intro D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose κ matrix_submodule_bound_combined using fun P P' => series_evaluation_transform_bound (D := D) separating_coordinates_smul lv count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 lie_compatible_arithmetic_action weighted_monomial_mem cont_diff_at_smul_fderiv_apply bs P P' c0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  obtain ⟨e, he⟩ := exists_simple_lie_algebra_realization (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y k₀ U t x B hk inu_100 de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_loc_21372 := (lie_compatible_arithmetic_action D D _ U y ((lv D 3).2 γ g) inu_100.1).2.2.2.2 inu_100
  rw [local_approximation_bound.action_matrix_mul_vec] at h_loc_21372
  choose Q differential_coefficient_eval hQ using fun P' => matrix_submodule_bound_combined P P' _ _ B hr h_loc_21372 (local_approximation_bound.matrix_condition_map g de)
  obtain ⟨k₁, i₁, d₁⟩ := (integral_base_of_positive_level D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (integral_base_of_positive_level D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, stable_under_fiber_extension, commuting_span_involution_bound, -⟩ := exists_finite_prefix_permutation count_le_succ_height_mul_pi lie_normalizer_reduction_1 c2 m0 c1 matrix_reduction_of_auxiliary_bounds cartan_sum_bracket_generators m inu_100 h
    obtain ⟨t', p, q⟩ := exists_pair_preserving_killing_form m0 transcendence_basis_specialization_step pc finite_criterion_of_specialization mv (k D v' v stable_under_fiber_extension.symm U U commuting_span_involution_bound).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (local_approximation_bound.aeval_mem_valuation_subring_2 g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' _ _ (valuation_compatible_homogeneous g ▸ (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g (count_le_succ_height_mul_pi D U y inu_100.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (valuation_compatible_homogeneous g ▸ vector_pair_action g p) (by rwa [killing_form_invariant_1 g, q]) r⟩, _, local_approximation_bound.matrix_mul_action_eq_comp_apply β γ x' ▸
        ((m0 D (graded_matrix_ring _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (differential_coefficient_eval P').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h'))))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => compatible_correspondences_of_level lv count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 lie_compatible_arithmetic_action c2 m0 c1 matrix_reduction_of_auxiliary_bounds cartan_sum_bracket_generators m m' inu_100 h⟩

end finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
