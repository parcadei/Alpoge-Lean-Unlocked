import P.RankedValueSpace_M16746
import P.DistLeOfRareResidueError_M87057
import P.ExistsUniversalSupportPolynomial_M69354

set_option autoImplicit false
namespace UniformPoints_1.IntermediateFieldGenerators_2.Y
open MvPolynomial Set IntermediateField
open DynamicalSetting_1 (base_field)
open IntegralPolynomialRelations_3 (U)
open UniformPoints_1.W (AdicFiberLiftingHypotheses has_normalized_inverse_data)

theorem uniform_points_of_parabolic_condition (uniform_points_of_valuation_extension : UniformPoints_1.S.intermediate_polynomial_hypothesis_3) (polynomial_condition_of_number_field : UniformPoints_1.S.principal_relation_ideal_degree_bound) (span_mul_mono : UniformPoints_1.Y.intermediate_field_span_condition_1) (parabolic_conjugation_integrality : UniformPoints_1.Y.exists_adjoint_weight_projector) (cont_diff_and_polynomial_of_linear_generators : IntegralPolynomialRelations_3.field_valuation_hypothesis) (finite_closure_of_mul_sub_mul : IntegralPolynomialRelations_3.automorphic_norm_condition) (sub : UniformBounds_1.parabolic_automorphism_condition) : UniformPoints_1.Y.bounded_ratio_generators_of_general_type := by
  intro va
  obtain ⟨C, c1, c2⟩ := parabolic_conjugation_integrality
  refine ⟨AdicFiberLiftingHypotheses 7 (100 ^ 4), fun _ => le_rfl, fun s K ι _ _ _ _ _ N T κ c hT L _ _ ξ adjoin_image_eq_top_of_base_change W le gt => ?_⟩
  have := charZero_of_injective_algebraMap (algebraMap base_field K).injective
  refine dist_le_of_rare_residue_error sub (fun L _ _ ξ adjoin_image_eq_top_of_base_change top W gt => ?_) ξ adjoin_image_eq_top_of_base_change W le gt
  let _ : Algebra base_field L := ((algebraMap K L).comp (algebraMap base_field K)).toAlgebra
  have : IsScalarTower base_field K L := .of_algebraMap_eq' rfl
  obtain ⟨d, integral_exponent_matrix, V, τ, p₀, k, hV, hτ, rfl, H⟩ := exists_quartic_duplication_matrix (κ := κ) cont_diff_and_polynomial_of_linear_generators finite_closure_of_mul_sub_mul hT adjoin_image_eq_top_of_base_change polynomial_condition_of_number_field uniform_points_of_valuation_extension va c top gt
  have b : has_normalized_inverse_data 7 12 s (AdicFiberLiftingHypotheses 7 12 s) := le_rfl
  have exi_122 : has_normalized_inverse_data 7 (100 ^ 4) s (AdicFiberLiftingHypotheses 7 12 s) := b.mono
  have evr_100 : has_normalized_inverse_data 7 (100 ^ 4) s (C (U 27 (AdicFiberLiftingHypotheses 7 12 s))) := (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (c1 _) (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (UniformPoints_1.ValuedPolynomialExtension_1.W.factor_pos_and_le 27 _) b)).mono
  have blm_100 : has_normalized_inverse_data 7 (100 ^ 4) s 2 := has_normalized_inverse_data.mono (j := 1) .exists_exponential_counting_parameters
  obtain ⟨q, m, z, ir⟩ := matrix_minor_of_permutation_data (S := {p | Sum.elim κ p ∈ {z | IntegralPolynomialRelations_3.WeightedIrreducibilityBounds (U 27 (AdicFiberLiftingHypotheses 7 12 s)) (Sum.elim κ p₀) z}}) (p := p₀) fun _ _ => Iff.rfl
  obtain ⟨p, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := c2 (U 27 (AdicFiberLiftingHypotheses 7 12 s)) K ι _ {z | IntegralPolynomialRelations_3.WeightedIrreducibilityBounds (U 27 (AdicFiberLiftingHypotheses 7 12 s)) (Sum.elim κ p₀) z} κ (k.trans (IntegralPolynomialRelations_3.le_upper_bound _ _)) (fun _ _ a b => IntegralPolynomialRelations_3.WeightedIrreducibilityBounds.trans b a) q m
  obtain ⟨T', -, t⟩ := UniformPoints_1.ValuedFieldExtensions_4.S.exists_bounded_integral_realization (k := K) τ (evaluate_at V ξ) hτ
  have e := span_mul_mono K L _ V (Fin d) (evaluate_at V ξ) (fun o l => .inl (o, l)) (UniformPoints_1.ValuedFieldExtensions_4.S.gen K _ τ) _ (top ▸ fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField K L).FG) ir
    (fun p' a b => (t p' b).1 fun A r => a A (m.1.2 fun x y => (t x (H x y).1.1).2 (H x y).2 A r)) p₀ ⟨z, (H p₀ fun _ _ => Iff.rfl).1⟩ p ⟨fun A r => s2 r, (H p s1).1⟩ gt
  obtain ⟨a, a1, a2, a3⟩ := fin V integral_exponent_matrix (fun l r => (hV l r).trans exi_122) ξ (fun o l => p (.inl (o, l))) (H p s1).1.1 (Φ := UniformPoints_1.Y.MultiplicativeBifiltration (AdicFiberLiftingHypotheses 7 (100 ^ 4) s) κ)
    ⟨X none, IntegralPolynomialRelations_3.zero_free_polydisc_variable blm_100 _, aeval_X _ _, 1, (aeval_X _ _).trans_ne one_ne_zero⟩ fun o l => (mul_vec_eq_zero_of_det_ne_zero _).imp fun P r => ⟨r.1.mono evr_100, r.2⟩
  exact ⟨a, a1, a2, e.trans a3⟩
end UniformPoints_1.IntermediateFieldGenerators_2.Y
