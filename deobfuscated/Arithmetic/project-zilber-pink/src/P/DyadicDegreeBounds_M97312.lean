import P.NumberFieldCoordinateConditions_M89191
import P.ExistsExponentialCountingParameters_M67857
import P.CountableFieldGrowthEstimate_M04983

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.IntegralExtensionTheory.DualDerivationBasis
open finite_scale_index PolynomialMethods.K PolynomialMethods.U.CoordinateComplexityBounds PolynomialMethods.F.adjoint_translation_formula

theorem dyadic_degree_bounds {b₀ b k κ : ℕ} (n δ e : ℕ) (h : 16 ≤ b) (l₀ : b₀ ≤ b) (l₁ : k ≤ b) (l : 16 * b * b ≤ κ) :
    exists_ring_maps_with_nilpotent_images 3 b * ((exists_ring_maps_with_nilpotent_images 3 b₀ * (exists_auxiliary_polynomial_degree_bound n b₀ (k * δ + 1) (16 * b₀ * (b * e)) + 1)) ^ 8 +
      (exists_ring_maps_with_nilpotent_images 3 b₀ * (exists_auxiliary_polynomial_degree_bound n b₀ (k * δ + 1) (16 * b₀ * 1) + 1)) ^ 8 + 1) ^ b ≤ characteristic_locus n κ δ e := by
  unfold exists_auxiliary_polynomial_degree_bound characteristic_locus
  have q : 256 * b ≤ κ := le_trans (by nlinarith) l
  have bracket_quadratic_form_le : k * δ ≤ κ * δ := Nat.mul_le_mul_right δ (by omega)
  have definable_formula_exists_arrays : 16 * b₀ * (b * e) ≤ κ * e := (mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right e ((Nat.mul_le_mul_right b (Nat.mul_le_mul_left 16 l₀)).trans l))
  have eva_104 : κ ≤ κ * κ := Nat.le_mul_self κ
  have definable_exists_finite_coefficient_data : κ * δ + κ * e + κ * κ ≤ (δ + e + κ) ^ 2 := by nlinarith [Nat.zero_le (δ * δ), Nat.zero_le (δ * e), Nat.zero_le (e * e)]
  have u : k * δ + 1 + 16 * b₀ * (b * e) + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have u' : k * δ + 1 + 16 * b₀ * 1 + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have admissible_of_bounded_matrix_tests : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have z := F.adjoint_translation_formula.term_le_fibre_bound (2 + (n ^ 2 + 60)) x
  have w : exists_ring_maps_with_nilpotent_images 3 b ≤ exists_ring_maps_with_nilpotent_images (2 + (n ^ 2 + 60)) x := F.adjoint_translation_formula.norm_word_sum_le (by omega) (by omega)
  have v : ∀ {t}, t ≤ x ^ 2 → (exists_ring_maps_with_nilpotent_images 3 b₀ * (exists_ring_maps_with_nilpotent_images (n ^ 2 + 60) t + 1)) ^ 8 ≤ exists_ring_maps_with_nilpotent_images (2 + (n ^ 2 + 60)) x ^ 24 := fun u => by
    have v := (F.adjoint_translation_formula.norm_word_sum_le (le_refl (n ^ 2 + 60)) (u.trans (F.adjoint_translation_formula.add_two_pow_le_pow (by omega) (by omega)))).trans_eq (refinement_add ..).symm
    generalize exists_ring_maps_with_nilpotent_images (2 + (n ^ 2 + 60)) x = y at *
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul ((valuation_refinement_mono_1 3 l₀).trans w) ((Nat.succ_le_succ v).trans
      (by nlinarith : y + 1 ≤ y * y))) 8).trans_eq (by ring)
  have v1 := v u
  have v2 := v u'
  refine le_trans ?_ (((F.adjoint_translation_formula.add_two_pow_le_pow (k := 1 + 25 * b) (by omega) (by omega)).trans_eq (refinement_add (2 + (n ^ 2 + 60)) 2 x).symm).trans
    (F.adjoint_translation_formula.norm_word_sum_le (by omega) le_rfl))
  generalize exists_ring_maps_with_nilpotent_images (2 + (n ^ 2 + 60)) x = y at *
  have p : 0 < y ^ 24 := pow_pos (by omega) _
  have p' : y ^ 24 * 3 ≤ y ^ 25 := Nat.mul_le_mul_left _ (by omega)
  rw [pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul w (Nat.pow_le_pow_left (by omega) b)

theorem top : polynomial_filtration_condition_2 := fun sp fl _ fr mv exists_uniform_adjoint_residual_bound cont_diff_at_smul_fderiv_apply aeval_mem_span_of_quotient_span F ok n L J M s m sl M0 lie_word_functional_list l r θ ζ local_congruence_of_intertwining => by
  have g := ok.transfer_invariant_valuation_predicate.1.toGradedFractionGenerators
  have b : ContainsSpecialLinear_1 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i := fun i => le_self_add.trans ((product_coordinate_model_of_automorphic_norm g b).up (Nat.zero_le i))
  have exists_bounded_lie_data_of_finite_index : ∀ i, projective_point_field_condition L ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ok.frame_residual n L _ b (exists_bounded_lie_data_of_finite_index 0) J m
  obtain ⟨θ', local_congruence_of_intertwining, back⟩ := mv n L J m J' derivation_coordinate_eq_sum M s r θ ζ local_congruence_of_intertwining
  refine back _ _ ?_
  clear back
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : IsHypersurfacePresentation, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ derivation_coordinate_eq_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : HeightGrowthBounds D ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := ⟨(product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 1, exists_bounded_lie_data_of_finite_index 1, deriv_eq_sub_base_value⟩
  have lv : Ari_100 M ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := ⟨M0, lie_word_functional_list, l.trans (o 1)⟩
  obtain ⟨S, N, not_countable_image_ball⟩ := exists_explicit_unit_ratio_bounds ok.dyadic_quadratic_valuation_bound
  have e2 := (product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 1
  have u0 : fixed_subfield ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2 := (ok.transfer_invariant_valuation_predicate.1.pair_eq_code_of_equality _).trans e2.ge
  obtain ⟨n1, ⟨k₀, power_growth_estimate_of_le_pow, bs⟩, -, eight_mul_sq_le_add_three_cube, -⟩ := N.nm D M _ sd lv
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) r 0 := ⟨local_congruence_of_intertwining.card.trans (o 0)⟩
  obtain ⟨Θ, k, a, shifted_commutator_sandwich_eq_zero, ch, ist_101, bounded_polynomial_projection⟩ := exists_uniform_adjoint_residual_bound D M k₀ _ _ r θ' _ ζ M0 lie_word_functional_list bs ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 2) (power_growth_estimate_of_le_pow.trans u0) (projective_image_criterion_mono local_congruence_of_intertwining (o 2))
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) k 2 := ⟨shifted_commutator_sandwich_eq_zero⟩
  obtain ⟨α, a1, a2, a3⟩ := G.exists_theta_orbit_separator (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.transfer_invariant_valuation_predicate D D α 0 M M _ sd sd lv lv a1 (fun _ => dependent_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have exists_gl_of_dyadic_inverse : bounded_automorphy_condition ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 9) (· ∈ PeriodGrowthBounds D.X ((S.C D).θ M)) := P.expression_bound_condition_mono ((((HasBoundedRelationComplexity.reindex_bounded_family (s := product_coordinate_model_of_automorphic_norm g b) (P.expression_bound_condition_mono gp u0)).comp _
    (fun x => (x, x)) _).symplectic_similitude_restriction fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((product_coordinate_model_of_automorphic_norm g b).up (by decide))
  have B := ((S.C D).base M M0 lie_word_functional_list).1
  obtain ⟨a', x1, deformed_anticommutator⟩ := cont_diff_at_smul_fderiv_apply D M _ _ _ M0 lie_word_functional_list B _ k a ch.hom.1 ch.hom.2 ist_101 _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 9) (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _) exists_gl_of_dyadic_inverse
    (P.expression_bound_condition_mono bounded_polynomial_projection (specializes_of_normalized_monomials g b 2 7 le_rfl))
  obtain ⟨-, -, ξ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, -⟩ := fl ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 19) {z | is_dependent_over_set ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 19) z} ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 19) fun _ => id
  have four_tuple_coordinates : ∀ z, is_dependent_over_set ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => unit_equation_ratio_height_le ▸ IntermediateField.subset_adjoin _ _ h
  have valuation_specialization_of_integral_generator := G.transport_le_integral_lift_bound g ok.transfer_invariant_valuation_predicate.2 s b
  have blm_100 : 65536 ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2 := (product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 2
  have exists_limit_polynomial_system := ok.exists_limit_polynomial_system D _ M _ sd (not_countable_image_ball D) lv
  have complex_of_rooted_direction_system := ok.complex_of_rooted_direction_system D _ M _ sd (not_countable_image_ball D) lv
  beta_reduce at exists_limit_polynomial_system complex_of_rooted_direction_system
  rw [show F ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) = (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2 from e2.symm] at exists_limit_polynomial_system complex_of_rooted_direction_system
  refine derivation_scalar_integrality_mono (aeval_mem_span_of_quotient_span D M _ r _ θ' Θ k _ a' ξ ζ ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20) _ _ _ ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩,
    fun y u => G.div_eq_of_homogeneous_elimination_1 (ch.par y u) (deformed_anticommutator y u), ch.inv⟩ (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _) (dependent_mono_1 map_zeta_ratio_inv_action (specializes_of_normalized_monomials g b 19 1 le_rfl)) ?_
    (fun m i => four_tuple_coordinates _ (dependent_mono_1 ((x1 m).2.2 i) (specializes_of_normalized_monomials g b 9 10 le_rfl)))
    (fr D M _ _ _ M0 lie_word_functional_list B ξ _ _ determinant_product_equations_of_fintype.tower_top.isAlgebraic (sp S D M M0 lie_word_functional_list ξ (four_tuple_coordinates _ (dependent_mono_1 eight_mul_sq_le_add_three_cube (u0.trans (product_coordinate_model_of_automorphic_norm g b).up)))) exists_limit_polynomial_system complex_of_rooted_direction_system (by omega)
      (o097893 _ _ _)) fun δ e => dyadic_degree_bounds _ δ e (o097893 _ _ _) (product_coordinate_model_of_automorphic_norm g b).up (o097893 _ _ _) ((o097893 (product_coordinate_model_of_automorphic_norm g b) _ 99).trans valuation_specialization_of_integral_generator)) (by omega)
    ((o097893 (product_coordinate_model_of_automorphic_norm g b) _ 99).trans valuation_specialization_of_integral_generator)
  obtain ⟨P, p0, -, p⟩ := local_congruence_of_intertwining.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

end PolynomialMethods.IntegralExtensionTheory.DualDerivationBasis
