import P.DropNonposOfZeroDirection_M64389
import P.ValuationFamilyCoefficientTransfer_M60825
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.R
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates lift_paired_indices)
open SiegelGeometry.scalar_extension_condition_1 (IC mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding)
variable {g M m n : ℕ}

theorem exists_common_power_bound_of_le_pow (m c : ℕ) (C : ℝ) : ∃ e : ℕ, ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have evr_100 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have blm_100 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have def_100 : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have par_102 : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (number_field_prime_condition_16.transform_pow (by positivity) evr_100 m)
  have auxiliary_height_bound : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := number_field_prime_condition_16.matrix_pow_prod_add_single hW evr_100 (number_field_prime_condition_16.mul_le_pow_add hW (by positivity) def_100 (number_field_prime_condition_16.mul_le_pow_add hW h3 evr_100 blm_100))
  have polynomial_matrix_data_1 : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨number_field_prime_condition_16.transform_le_transform_iff hW (number_field_prime_condition_16.transform_pow (by positivity) (number_field_prime_condition_16.matrix_pow_prod_add_single hW (number_field_prime_condition_16.matrix_pow_prod_add_single hW par_102 auxiliary_height_bound) def_100) c) (Nat.le_add_right _ _),
    number_field_prime_condition_16.transform_le_transform_iff hW (number_field_prime_condition_16.mul_le_pow_add hW (by positivity) (hk.trans (number_field_prime_condition_16.translated_subobject_le hW k))
      (number_field_prime_condition_16.matrix_pow_prod_add_single hW (number_field_prime_condition_16.mul_le_pow_add hW (by positivity) (number_field_prime_condition_16.matrix_pow_prod_add_single hW par_102 polynomial_matrix_data_1) auxiliary_height_bound) polynomial_matrix_data_1)) (Nat.le_add_left _ _)⟩
theorem finite_conjugates_of_integral_tuple {σ L F : Type} [Field L] [CharZero L] [Field F] {S : Fin m → F} {X Z N : ℕ} {T : σ → L} {ξ : Fin m → L}
    {ev : divisor_section_space_1 T →+* F} (MonomialPhaseOperator : ProjectiveImageCriterion S X Z T ξ ev N) (i : Fin m) : scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels T (N * ξ i) ≤ X := by
  have := MonomialPhaseOperator.basis.isAlgebraic_field
  have := (Set.finite_range ξ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := matrix_submodule T) (S := Set.range ξ) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  let a : IntermediateField.adjoin (matrix_submodule T) (Set.range ξ) :=
    ⟨N * ξ i, mul_mem (natCast_mem _ N) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  have h := (minpoly.natDegree_le (A := matrix_submodule T) a).trans MonomialPhaseOperator.rank
  rwa [IntermediateField.minpoly_eq] at h
theorem eval_eq_zero_of_specialization {σ L : Type} [Field L] {T : σ → L} (φ : divisor_section_space_1 T →+* ℂ) {a : L} (h : a ∈ divisor_section_space_1 T)
    {P : Polynomial (MvPolynomial σ ℤ)} (e : P.eval₂ (eval_int_mv_polynomial T) a = 0) :
    P.eval₂ (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom (val φ a) = 0 := by
  have h1 := congrArg (val φ) e
  have h2 : ∀ f, eval_int_mv_polynomial T f ∈ divisor_section_space_1 T := scalar_extension_condition_1.aeval_mem_of_integral_coeffs (divisor_section_space_1 T) (scalar_extension_condition_1.coordinate_mem_generated T)
  rw [Polynomial.eval₂_eq_sum_range, scalar_extension_condition_1.place_val_linear_combination φ _ fun k _ => mul_mem (h2 _) (pow_mem h k), scalar_extension_condition_1.place_val_zero] at h1
  rw [Polynomial.eval₂_eq_sum_range, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scalar_extension_condition_1.residue_congr_mul φ (h2 _) (pow_mem h k), scalar_extension_condition_1.eval_int_eq_aeval, scalar_extension_condition_1.valuation_bound_of_curve_expansion φ h, scalar_extension_condition_1.place_aeval φ (scalar_extension_condition_1.coordinate_mem_generated T)]; rfl

theorem exists_uniform_integral_span_bound (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (h3 : scalar_extension_condition_1.binary_cubic_covariant) (level_subgroup_of_matrix_and_polynomial : finite_place_chordal_distance_properties.level_subgroup) (polynomial_bound_of_joint_filtration : finite_place_chordal_distance_properties.bounded_integral_relation_of_rational) : radius_degree_condition := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, -, c, c', η, c1, c2, -, red, -, AnalyticParametrization⟩, -⟩, -, ce, pairing_bound_of_geometric_decay⟩
  obtain ⟨C, hC⟩ := polynomial_bound_of_joint_filtration g M c' 𝒯 AnalyticParametrization c1
  obtain ⟨e, he⟩ := exists_common_power_bound_of_le_pow m ce C
  refine ⟨e, fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ MonomialPhaseOperator hX hY IterateGrowthBounds W hW p hp ⟨q, a, q0, bracket_quadratic_form_le, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := IterateGrowthBounds.homogeneous_system_of_integral_extension p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, reindex_fin_succ_apply]
  have wed_100 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [scalar_extension_condition_1.residue_congr_mul φ (natCast_mem _ N) (mem_of_nat_mul_mem MonomialPhaseOperator.pos (MonomialPhaseOperator.hs i).1), scalar_extension_condition_1.val_nat_cast, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, le_one_sub_inv_mul⟩ := h3 _ L T MonomialPhaseOperator.basis _ (MonomialPhaseOperator.hs i).1
      have iterate_two_pow_le_ack := eval_eq_zero_of_specialization φ (MonomialPhaseOperator.hs i).matrix_relation_of_mem (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, wed_100] at iterate_two_pow_le_ack
      have := number_field_prime_condition_16.specialized_polynomial_root_bound a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (le_one_sub_inv_mul _ _ (one_le_pow₀ one_le_two) (MonomialPhaseOperator.hs i) k)).1) _ iterate_two_pow_le_ack
      exact ⟨this.1, this.2.trans (a2 ▸ finite_conjugates_of_integral_tuple MonomialPhaseOperator i)⟩
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := number_field_prime_condition_16.eventually_bounded_projective_degree _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast MonomialPhaseOperator.pos.ne')
  have scaled_product_le_scaled_sq : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have combine_arithmetic_bounds : finite_place_chordal_distance_properties.GeneratedFunctionAlgebra M k (affine_height_le_of_pullback_vanishes p.2) := ⟨hτ, shifted_commutator_sandwich_eq_zero, hz ▸ scaled_product_le_scaled_sq _, fun c₁ c => by
    have := div_mem (scaled_product_le_scaled_sq (I.u c)) (scaled_product_le_scaled_sq (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, tangent_minor_cross_identity, tangent_minor_cross_identity, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : finite_place_chordal_distance_properties.arithmetic_point_condition M k (affine_height_le_of_pullback_vanishes p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / number_field_evaluation_estimate M (affine_height_le_of_pullback_vanishes p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← tangent_minor_cross_identity, ← (hr c).1, mul_assoc]
    refine ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have sum_mul_map_sub_sum : ∀ x ∈ divisor_section_space_1 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [scalar_extension_condition_1.val_of_cross_mul _ hx, scalar_extension_condition_1.val_of_cross_mul _ hx]; rfl
    have evr_100 := (MonomialPhaseOperator.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [sum_mul_map_sub_sum _ (scalar_extension_condition_1.coordinate_mem_generated T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [sum_mul_map_sub_sum _ (MonomialPhaseOperator.hs _).matrix_relation_of_mem, wed_100] at evr_100
    have blm_100 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (evr_100.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := he X Y _ W hX hY hW (by simpa using mul_106)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := pairing_bound_of_geometric_decay _ k _ combine_arithmetic_bounds ho
  obtain ⟨γ, hγ⟩ := red _ hτ
  obtain ⟨ist_101, ite_101⟩ := (level_subgroup_of_matrix_and_polynomial g γ _).2 M c' 𝒯 k AnalyticParametrization hM combine_arithmetic_bounds
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [lift_paired_indices, show sym (act_on_analytic_coordinates γ (invariant_form_block false p.2.1)) = _ from sym_of_symmetric (number_field_prime_condition_16.valuation_estimate_action exists_square_decomposition_of_quartic γ hτ).1.1]
  exact ((hC _ k _ (PolynomialMatrixBounds.valuation_family_coefficient_transfer hγ c2 c1.le) ist_101 (ite_101 _ ho) i j).trans power_growth_estimate_of_le_pow).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])

end SiegelGeometry.weighted_degree_sequence_condition.R
