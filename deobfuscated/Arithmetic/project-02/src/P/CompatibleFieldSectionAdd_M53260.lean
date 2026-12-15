import P.GradedDomain_M59361
noncomputable section
namespace w_arith.EffectiveForm_1
namespace PolynomialAtlas
open MvPolynomial IntermediateFieldIndependence_2
open scoped Classical

section
variable (hD : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) (h_loc_13041 : intermediate_field_polynomial_condition_8) (hP : BivariateEncodingLaws) (hR : SubmoduleLimitModel)
variable {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates}
include hD hT h_loc_13041 hP hR

theorem compatible_field_section_add (hC : TranscendentalParameter Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : compatible_field_section Γ C φ) (hψ : compatible_field_section Γ C ψ) :
    compatible_field_section Γ C fun π x => φ π x + ψ π x := by
  obtain ⟨D, packing_degree_bound_1, h_loc_4093, h_mem_12⟩ := absolute_value_extension_estimate hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, cartan_sum_bracket_generators, he⟩ := hφ.1
  obtain ⟨e', h_arg_4398, lie_bracket_eq_zero_of_ne⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, cartan_sum_bracket_generators.add h_arg_4398, fun π x =>
    ((h_loc_13041 ℂ _).add _ _).trans (Nat.add_le_add (he π x) (lie_bracket_eq_zero_of_ne π x))⟩, ?_⟩
  have matrix_geometry_identity := hC.pull (local_section_morphism Γ)
  have h_loc_14417 : SublatticeShiftAndTailConditions fun p => D ((local_section_morphism Γ).par p) := packing_degree_bound_1.comp (local_section_morphism Γ).inertia_action_of_finite_order
  have v1 : parameterized_family_condition (local_section_transform_2 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := parameterized_family_precomp (hD.var (Γ := GradedDomain Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : parameterized_family_condition (local_section_transform_2 Γ) (fun _ => B) fun _ x w => x.2 (false, w) := parameterized_family_precomp (hD.var (Γ := GradedDomain Γ) fun _ => Bool × B) fun _ w => (false, w)
  have filtered_prime_power_condition : parameterized_family_condition (local_section_transform_2 Γ) (fun _ => B) fun _ x => x.1.2 := parameterized_family_condition.pull (hD.var _) (Hom.family_projection (GradedDomain Γ) _)
  have scaled_corrections_mem_valuation_subring := polynomial_generator_differentiability hD hP h_loc_14417 v1 true
  have has_maximal_galois_displacement := polynomial_generator_differentiability hD hP h_loc_14417 v1 false
  have BinaryPolynomial_1 := polynomial_generator_differentiability hD hP h_loc_14417 v2 true
  have weighted_value_condition := polynomial_generator_differentiability hD hP h_loc_14417 v2 false
  have Z := fun {r} (hr : ThetaDivisionTower (local_section_transform_2 Γ) r) => theta_aeval_eq_zero_predicate hD hT hP matrix_geometry_identity hr
  refine matrix_abs_value.congr (matrix_bound_exists hD (Γ := GradedDomain Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).bounded_aeval_of_common_denominator (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).bounded_aeval_of_common_denominator (D p.1) (fun w => v (false, w)) ∧
      ¬aeval (C p.1 x.1).z (cont_diff_and_polynomial_of_linear_generators (D p.1) fun m => v (true, false, m)) = 0 ∧
      ¬aeval (C p.1 x.1).z (cont_diff_and_polynomial_of_linear_generators (D p.1) fun m => v (false, false, m)) = 0 ∧
      aeval (C p.1 x.1).z (cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (true, true, m)) * cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (false, false, m)) +
        cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (false, true, m)) * cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (true, false, m)) * cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).bounded_aeval_of_common_denominator p.2 x.2)
    (hD.and (matrix_predicate_of_family hD (hφ.pull (local_section_morphism Γ)) h_loc_14417 v1) (hD.and (matrix_predicate_of_family hD (hψ.pull (local_section_morphism Γ)) h_loc_14417 v2)
      (hD.and (hD.not (Z has_maximal_galois_displacement)) (hD.and (hD.not (Z weighted_value_condition))
        (matrix_bound_aeval hD hT hP matrix_geometry_identity (theta_division_tower_add hT (theta_division_tower_mul hT scaled_corrections_mem_valuation_subring weighted_value_condition) (theta_division_tower_mul hT BinaryPolynomial_1 has_maximal_galois_displacement)) (theta_division_tower_mul hT has_maximal_galois_displacement weighted_value_condition)
          (polynomial_generator_differentiability hD hP (SublatticeShiftAndTailConditions.snd SublatticeShiftAndTailConditions.id') filtered_prime_power_condition true) (polynomial_generator_differentiability hD hP (SublatticeShiftAndTailConditions.snd SublatticeShiftAndTailConditions.id') filtered_prime_power_condition false))))))) fun p x => ?_
  show φ p.1 x.1 + ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_common_denominator_representation hR hP (hn p.1 x.1) (h_loc_4093 p.1 x.1) (h_mem_12 p.1 x.1)
    refine ⟨v, e1, e2, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, ?_⟩
    rw [← h, e1, e2, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, eq_comm, div_add_div_eq_iff map_zeta_ratio_inv_action determinant_product_equations_of_fintype]
    simp only [map_add, map_mul]
  · rintro ⟨v, e1, e2, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, h⟩
    rw [e1, e2, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, div_add_div_eq_iff map_zeta_ratio_inv_action determinant_product_equations_of_fintype, ← h]
    simp only [map_add, map_mul]

theorem compatible_field_section_mul (hC : TranscendentalParameter Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : compatible_field_section Γ C φ) (hψ : compatible_field_section Γ C ψ) :
    compatible_field_section Γ C fun π x => φ π x * ψ π x := by
  obtain ⟨D, packing_degree_bound_1, h_loc_4093, h_mem_12⟩ := absolute_value_extension_estimate hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, cartan_sum_bracket_generators, he⟩ := hφ.1
  obtain ⟨e', h_arg_4398, lie_bracket_eq_zero_of_ne⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, cartan_sum_bracket_generators.add h_arg_4398, fun π x =>
    ((h_loc_13041 ℂ _).mul _ _).trans (Nat.add_le_add (he π x) (lie_bracket_eq_zero_of_ne π x))⟩, ?_⟩
  have matrix_geometry_identity := hC.pull (local_section_morphism Γ)
  have h_loc_14417 : SublatticeShiftAndTailConditions fun p => D ((local_section_morphism Γ).par p) := packing_degree_bound_1.comp (local_section_morphism Γ).inertia_action_of_finite_order
  have v1 : parameterized_family_condition (local_section_transform_2 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := parameterized_family_precomp (hD.var (Γ := GradedDomain Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : parameterized_family_condition (local_section_transform_2 Γ) (fun _ => B) fun _ x w => x.2 (false, w) := parameterized_family_precomp (hD.var (Γ := GradedDomain Γ) fun _ => Bool × B) fun _ w => (false, w)
  have filtered_prime_power_condition : parameterized_family_condition (local_section_transform_2 Γ) (fun _ => B) fun _ x => x.1.2 := parameterized_family_condition.pull (hD.var _) (Hom.family_projection (GradedDomain Γ) _)
  have scaled_corrections_mem_valuation_subring := polynomial_generator_differentiability hD hP h_loc_14417 v1 true
  have has_maximal_galois_displacement := polynomial_generator_differentiability hD hP h_loc_14417 v1 false
  have BinaryPolynomial_1 := polynomial_generator_differentiability hD hP h_loc_14417 v2 true
  have weighted_value_condition := polynomial_generator_differentiability hD hP h_loc_14417 v2 false
  refine matrix_abs_value.congr (matrix_bound_exists hD (Γ := GradedDomain Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).bounded_aeval_of_common_denominator (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).bounded_aeval_of_common_denominator (D p.1) (fun w => v (false, w)) ∧
      aeval (C p.1 x.1).z (cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (true, true, m)) * cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (false, true, m))) /
      aeval (C p.1 x.1).z (cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (true, false, m)) * cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).bounded_aeval_of_common_denominator p.2 x.2)
    (hD.and (matrix_predicate_of_family hD (hφ.pull (local_section_morphism Γ)) h_loc_14417 v1) (hD.and (matrix_predicate_of_family hD (hψ.pull (local_section_morphism Γ)) h_loc_14417 v2)
        (matrix_bound_aeval hD hT hP matrix_geometry_identity (theta_division_tower_mul hT scaled_corrections_mem_valuation_subring BinaryPolynomial_1) (theta_division_tower_mul hT has_maximal_galois_displacement weighted_value_condition)
          (polynomial_generator_differentiability hD hP (SublatticeShiftAndTailConditions.snd SublatticeShiftAndTailConditions.id') filtered_prime_power_condition true) (polynomial_generator_differentiability hD hP (SublatticeShiftAndTailConditions.snd SublatticeShiftAndTailConditions.id') filtered_prime_power_condition false))))) fun p x => ?_
  show φ p.1 x.1 * ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, -, -⟩ := exists_common_denominator_representation hR hP (hn p.1 x.1) (h_loc_4093 p.1 x.1) (h_mem_12 p.1 x.1)
    refine ⟨v, e1, e2, ?_⟩
    rw [← h, e1, e2, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, div_mul_div_comm]
    simp only [map_mul]
  · rintro ⟨v, e1, e2, h⟩
    rw [e1, e2, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, div_mul_div_comm, ← h]
    simp only [map_mul]

theorem compatible_field_section_inv (hC : TranscendentalParameter Γ C) {φ : ∀ π x, (C π x).K} (hφ : compatible_field_section Γ C φ) : compatible_field_section Γ C fun π x => (φ π x)⁻¹ := by
  obtain ⟨D, packing_degree_bound_1, h_loc_4093, -⟩ := absolute_value_extension_estimate hD hT hP hR hC hφ hφ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, cartan_sum_bracket_generators, he⟩ := hφ.1
  refine ⟨⟨e, cartan_sum_bracket_generators, fun π x => ((h_loc_13041 ℂ _).inv _).trans_le (he π x)⟩, ?_⟩
  have matrix_geometry_identity := hC.pull (local_section_morphism Γ)
  have h_loc_14417 : SublatticeShiftAndTailConditions fun p => D ((local_section_morphism Γ).par p) := packing_degree_bound_1.comp (local_section_morphism Γ).inertia_action_of_finite_order
  have v1 : parameterized_family_condition (local_section_transform_2 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := parameterized_family_precomp (hD.var (Γ := GradedDomain Γ) fun _ => Bool × B) fun _ w => (true, w)
  have filtered_prime_power_condition : parameterized_family_condition (local_section_transform_2 Γ) (fun _ => B) fun _ x => x.1.2 := parameterized_family_condition.pull (hD.var _) (Hom.family_projection (GradedDomain Γ) _)
  refine matrix_abs_value.congr (matrix_bound_exists hD (Γ := GradedDomain Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).bounded_aeval_of_common_denominator (D p.1) (fun w => v (true, w)) ∧
      aeval (C p.1 x.1).z (cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (cont_diff_and_polynomial_of_linear_generators (D p.1) (fun m => v (true, true, m))) = (C p.1 x.1).bounded_aeval_of_common_denominator p.2 x.2)
    (hD.and (matrix_predicate_of_family hD (hφ.pull (local_section_morphism Γ)) h_loc_14417 v1)
        (matrix_bound_aeval hD hT hP matrix_geometry_identity (polynomial_generator_differentiability hD hP h_loc_14417 v1 false) (polynomial_generator_differentiability hD hP h_loc_14417 v1 true)
          (polynomial_generator_differentiability hD hP (SublatticeShiftAndTailConditions.snd SublatticeShiftAndTailConditions.id') filtered_prime_power_condition true) (polynomial_generator_differentiability hD hP (SublatticeShiftAndTailConditions.snd SublatticeShiftAndTailConditions.id') filtered_prime_power_condition false)))) fun p x => ?_
  show (φ p.1 x.1)⁻¹ = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, -⟩ := exists_common_denominator_representation hR hP (hn p.1 x.1) (h_loc_4093 p.1 x.1) (h_loc_4093 p.1 x.1)
    refine ⟨v, e1, ?_⟩
    rw [← h, e1, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, inv_div]
  · rintro ⟨v, e1, h⟩
    rw [e1, ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, inv_div, ← h]

end
end PolynomialAtlas
end w_arith.EffectiveForm_1

