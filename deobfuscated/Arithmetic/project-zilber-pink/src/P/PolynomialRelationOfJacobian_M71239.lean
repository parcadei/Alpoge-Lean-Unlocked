import Mathlib
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.ExistsBoundedLocalIdealExpansion_M91288
import P.RatFuncTransformDiv_M40213
import P.DifferentialAnticommutesWithAction_M62410
import P.RationalFunctionDerivationIdentity_M36797

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.V.RationalCoefficients

open Polynomial

noncomputable section

theorem polynomial_relation_of_jacobian (h2b : residue_matrix_condition_6.V.arithmetic_weierstrass_hypothesis) (h5 : residue_matrix_condition_6.V.polynomial_jacobian_condition_1) : residue_matrix_condition_6.V.weierstrass_arithmetic_condition_27 := by
  intro characteristic_locus _ _ _ l hlo_200 level_ne_one C _ δ hδ
  have h_le_5284 : l - 1 ≠ 0 := sub_ne_zero.mpr level_ne_one
  have hcard : 0 < Nat.card C := Nat.card_pos
  have hn : (residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have analytic_norm_bound_eq : residue_matrix_condition_6.Q l C ^ 3 - residue_matrix_condition_6.R l C ^ 2 ≠ 0 := by
    have h := h5 characteristic_locus l hlo_200 level_ne_one C
    simpa [residue_matrix_condition_6.real_regularity_at, residue_matrix_condition_6.weierstrass_coordinates_1, residue_matrix_condition_6.weierstrass_index_2, residue_matrix_condition_6.has_deriv_at_matrix_subst] using h
  have matrix_submodule_condition_23 : residue_matrix_condition_6.R l C ^ 2 - residue_matrix_condition_6.Q l C ^ 3 ≠ 0 := by
    intro h; apply analytic_norm_bound_eq; linear_combination -h
  have h_loc_7121 : 2 * residue_matrix_condition_6.a l * l * (l - 1) = 1 := by
    rw [residue_matrix_condition_6.a]; field_simp
  set shifted_commutator_sandwich_eq_zero : characteristic_locus := (2 * residue_matrix_condition_6.R l C * δ (residue_matrix_condition_6.R l C) - 3 * residue_matrix_condition_6.Q l C ^ 2 * δ (residue_matrix_condition_6.Q l C)) /
    (6 * (residue_matrix_condition_6.R l C ^ 2 - residue_matrix_condition_6.Q l C ^ 3)) with h_arg_2495
  set mul_106 : characteristic_locus := (2 * residue_matrix_condition_6.Q l C * δ (residue_matrix_condition_6.R l C) - 3 * residue_matrix_condition_6.R l C * δ (residue_matrix_condition_6.Q l C)) /
    (6 * (residue_matrix_condition_6.R l C ^ 2 - residue_matrix_condition_6.Q l C ^ 3)) with h_arg_3686
  have h_le_6249 : δ (residue_matrix_condition_6.Q l C) = 2 * residue_matrix_condition_6.Q l C * shifted_commutator_sandwich_eq_zero - 2 * residue_matrix_condition_6.R l C * mul_106 := by
    rw [h_arg_2495, h_arg_3686]; field_simp; ring
  have h_loc_23798 : δ (residue_matrix_condition_6.R l C) = 3 * residue_matrix_condition_6.R l C * shifted_commutator_sandwich_eq_zero - 3 * residue_matrix_condition_6.Q l C ^ 2 * mul_106 := by
    rw [h_arg_2495, h_arg_3686]; field_simp; ring
  set ι := algebraMap characteristic_locus (RatFunc characteristic_locus) with hι
  have h_inj_60 : Function.Injective ι := (algebraMap characteristic_locus (RatFunc characteristic_locus)).injective
  set x : RatFunc characteristic_locus := RatFunc.X with h_arg_1444
  set F := algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (residue_matrix_condition_6.f l) with h_loc_13165
  set constraint_indicator_product := algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (residue_matrix_condition_6.f l)) with h_arg_14807
  set X := residue_matrix_condition_6.V.weighted_pair_height l C with h_loc_21112
  set CompatibleLieEmbedding := residue_matrix_condition_6.CompatibleLieEmbedding l C with h_arg_4249
  set arithmetic_lie_lift : RatFunc characteristic_locus := ((residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l C : ℕ) : RatFunc characteristic_locus) with h_arg_1602
  have h_loc_11542 : has_deriv_at_linear_exp_action x = 1 := rat_func_derivative_variable
  have h_loc_16478 : differential_anticommutes_with_action δ x = 0 := rat_func_aux_derivative_variable δ
  have hdc : ∀ c : characteristic_locus, has_deriv_at_linear_exp_action (ι c) = 0 := rational_derivative_constant
  have normalized_weight_parameter_eq : ∀ c : characteristic_locus, differential_anticommutes_with_action δ (ι c) = ι (δ c) := extended_derivation_constant_1 δ
  have hF : F = x * (x - 1) * (x - ι l) := by
    rw [h_loc_13165, residue_matrix_condition_6.f, map_mul, map_mul, map_sub, map_sub, map_one, RatFunc.algebraMap_X, algebra_map_constant]
  have dimension_eq : constraint_indicator_product = 3 * x ^ 2 - 2 * (1 + ι l) * x + ι l := by
    rw [h_arg_14807, ← ratfunc_derivative_polynomial, ← h_loc_13165, hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, h_loc_11542, hdc]
    ring
  have hF0 : F ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero ?_
    rw [residue_matrix_condition_6.f]
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
    simpa using X_sub_C_ne_zero (1 : characteristic_locus)
  have hM : ∀ z, residue_matrix_condition_6.M l z = constraint_indicator_product * z + 2 * F * has_deriv_at_linear_exp_action z := by
    intro z; rw [residue_matrix_condition_6.M, rat_func_transform_eq_derivative]
  have hV1 : X = x + ι (residue_matrix_condition_6.p l C) - (constraint_indicator_product * CompatibleLieEmbedding + 2 * F * has_deriv_at_linear_exp_action CompatibleLieEmbedding) := by
    rw [← hM]; exact residue_matrix_condition_6.V.rational_field_weierstrass_identity characteristic_locus l C
  have hV2 : F * has_deriv_at_linear_exp_action X ^ 2 = arithmetic_lie_lift * (X ^ 3 - 3 * ι (residue_matrix_condition_6.Q l C) * X + 2 * ι (residue_matrix_condition_6.R l C)) := by
    have h := h2b characteristic_locus l hlo_200 level_ne_one C
    rw [residue_matrix_condition_6.weierstrass_cubic_eq l C hn, rat_func_transform_eq_derivative] at h
    simp only [map_add, map_sub, map_mul, map_ofNat, aeval_X, aeval_C, aeval_X_pow] at h
    exact h
  have h_loc_6109 : arithmetic_lie_lift = ι (residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) := by rw [h_arg_1602, map_natCast]
  have h_ne_zero_67 : arithmetic_lie_lift ≠ 0 := by
    rw [h_loc_6109]; exact (map_ne_zero ι).mpr hn
  have hdn : has_deriv_at_linear_exp_action arithmetic_lie_lift = 0 := by rw [h_loc_6109]; exact hdc _
  have smo_100 : differential_anticommutes_with_action δ arithmetic_lie_lift = 0 := by rw [h_loc_6109, normalized_weight_parameter_eq, Derivation.map_natCast, map_zero]
  have h_le_2620 : differential_anticommutes_with_action δ (ι l) = 1 := by rw [normalized_weight_parameter_eq, hδ, map_one]
  have ha : 2 * ι (residue_matrix_condition_6.a l) * ι l * (ι l - 1) = 1 := by
    have h := congrArg ι h_loc_7121
    simpa only [map_mul, map_sub, map_one, map_ofNat] using h
  have hX1 : has_deriv_at_linear_exp_action X ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := exists_constant_of_derivative_zero X h0
    have h_loc_3483 : residue_matrix_condition_6.M l CompatibleLieEmbedding = ι (residue_matrix_condition_6.p l C - c) + ι 1 * x := by
      rw [hM, map_sub, map_one]; linear_combination hV1 - hc
    have := (residue_matrix_condition_6.V.rational_field_estimate characteristic_locus l hlo_200 level_ne_one CompatibleLieEmbedding _ _ h_loc_3483).2.2
    exact one_ne_zero this
  have heq' : differential_anticommutes_with_action δ (ι (residue_matrix_condition_6.Q l C)) = 2 * ι (residue_matrix_condition_6.Q l C) * ι shifted_commutator_sandwich_eq_zero - 2 * ι (residue_matrix_condition_6.R l C) * ι mul_106 := by
    rw [normalized_weight_parameter_eq, h_le_6249]; simp only [map_sub, map_mul, map_ofNat]
  have h_loc_18945 : differential_anticommutes_with_action δ (ι (residue_matrix_condition_6.R l C)) = 3 * ι (residue_matrix_condition_6.R l C) * ι shifted_commutator_sandwich_eq_zero - 3 * ι (residue_matrix_condition_6.Q l C) ^ 2 * ι mul_106 := by
    rw [normalized_weight_parameter_eq, h_loc_23798]; simp only [map_sub, map_mul, map_ofNat, map_pow]
  have hs1 := rational_function_derivation_identity has_deriv_at_linear_exp_action (differential_anticommutes_with_action δ) x (ι l) (ι (residue_matrix_condition_6.p l C)) (ι (residue_matrix_condition_6.Q l C)) (ι (residue_matrix_condition_6.R l C)) arithmetic_lie_lift
    (ι (residue_matrix_condition_6.a l)) (ι shifted_commutator_sandwich_eq_zero) (ι mul_106) CompatibleLieEmbedding X F constraint_indicator_product rat_func_derivative_variable (rat_func_aux_derivative_variable δ) (hdc _) h_le_2620 (hdc _)
    heq' (hdc _) h_loc_18945 hdn smo_100 (hdc _) (hdc _) (hdc _)
    (commute_local_parameter_pow δ) hF dimension_eq hV1 hV2 hX1 hF0 ha
  obtain ⟨z, h_arg_1171⟩ : ∃ z, z = (differential_anticommutes_with_action δ X - (ι mul_106 * X ^ 2 + ι shifted_commutator_sandwich_eq_zero * X - 2 * ι (residue_matrix_condition_6.Q l C) * ι mul_106) +
      2 * ι (residue_matrix_condition_6.a l) * x * (x - 1) * has_deriv_at_linear_exp_action X - ι mul_106 * F * CompatibleLieEmbedding * has_deriv_at_linear_exp_action X) / (has_deriv_at_linear_exp_action X * F) := ⟨_, rfl⟩
  rw [← h_arg_1171] at hs1
  have h_loc_5860 : residue_matrix_condition_6.M l z = ι (shifted_commutator_sandwich_eq_zero - mul_106 * residue_matrix_condition_6.p l C - 2 * residue_matrix_condition_6.a l * l) + ι (2 * residue_matrix_condition_6.a l - mul_106) * x := by
    rw [hM, hs1]; simp only [map_sub, map_mul, map_ofNat]
  obtain ⟨h_loc_8439, hα, hβ⟩ := residue_matrix_condition_6.V.rational_field_estimate characteristic_locus l hlo_200 level_ne_one z _ _ h_loc_5860
  have valuation_condition_of_analytic_hypotheses : mul_106 = 2 * residue_matrix_condition_6.a l := by linear_combination -hβ
  have val_151 : shifted_commutator_sandwich_eq_zero = 2 * residue_matrix_condition_6.a l * (residue_matrix_condition_6.p l C + l) := by linear_combination hα + residue_matrix_condition_6.p l C * valuation_condition_of_analytic_hypotheses
  have hη : differential_anticommutes_with_action δ X = (2 * ι (residue_matrix_condition_6.a l) * X ^ 2 + 2 * ι (residue_matrix_condition_6.a l) * (ι (residue_matrix_condition_6.p l C) + ι l) * X -
      2 * ι (residue_matrix_condition_6.Q l C) * (2 * ι (residue_matrix_condition_6.a l))) - 2 * ι (residue_matrix_condition_6.a l) * x * (x - 1) * has_deriv_at_linear_exp_action X +
      2 * ι (residue_matrix_condition_6.a l) * F * CompatibleLieEmbedding * has_deriv_at_linear_exp_action X := by
    have h_loc_10060 : ι mul_106 = 2 * ι (residue_matrix_condition_6.a l) := by rw [valuation_condition_of_analytic_hypotheses, map_mul, map_ofNat]
    have h_loc_5511 : ι shifted_commutator_sandwich_eq_zero = 2 * ι (residue_matrix_condition_6.a l) * (ι (residue_matrix_condition_6.p l C) + ι l) := by
      rw [val_151, map_mul, map_mul, map_add, map_ofNat]
    rw [h_loc_8439, eq_comm, div_eq_zero_iff] at h_arg_1171
    rcases h_arg_1171 with h | h
    · rw [h_loc_5511, h_loc_10060] at h; linear_combination h
    · exact absurd h (mul_ne_zero hX1 hF0)
  have analytic_differentiability_14 := uniformized_map_torsion has_deriv_at_linear_exp_action (ι (residue_matrix_condition_6.Q l C)) (ι (residue_matrix_condition_6.R l C)) arithmetic_lie_lift X F constraint_indicator_product
    (by rw [h_loc_13165, h_arg_14807, ratfunc_derivative_polynomial]) (hdc _) (hdc _) hdn hV2 hX1
  have det_eq_weight_two_minor := rat_func_derivation_identity has_deriv_at_linear_exp_action (differential_anticommutes_with_action δ) x (ι l) (ι (residue_matrix_condition_6.p l C)) (ι (residue_matrix_condition_6.Q l C)) arithmetic_lie_lift (ι (residue_matrix_condition_6.a l)) CompatibleLieEmbedding X F constraint_indicator_product
    rat_func_derivative_variable (rat_func_aux_derivative_variable δ) (hdc _) h_le_2620 hdn (hdc _) (hdc _) (commute_local_parameter_pow δ) hF dimension_eq hV1 analytic_differentiability_14 hη h_ne_zero_67 ha
  have h_loc_21970 := det_eq_weight_two_minor
  rw [← hM, normalized_weight_parameter_eq] at h_loc_21970
  have h_loc_23100 : residue_matrix_condition_6.M l (differential_anticommutes_with_action δ CompatibleLieEmbedding + ι (residue_matrix_condition_6.a l) * (has_deriv_at_linear_exp_action X / arithmetic_lie_lift + (X + 3 * x - 2 - ι (residue_matrix_condition_6.p l C)) * CompatibleLieEmbedding +
      2 * x * (x - 1) * has_deriv_at_linear_exp_action CompatibleLieEmbedding - 1)) =
      ι (δ (residue_matrix_condition_6.p l C) - residue_matrix_condition_6.a l * (residue_matrix_condition_6.p l C ^ 2 + 2 * l * residue_matrix_condition_6.p l C + l - residue_matrix_condition_6.Q l C)) + ι 0 * x := by
    rw [h_loc_21970]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_zero]
  have hp := (residue_matrix_condition_6.V.rational_field_estimate characteristic_locus l hlo_200 level_ne_one _ _ _ h_loc_23100).2.1
  have h_mem_1783 : δ (residue_matrix_condition_6.p l C) = residue_matrix_condition_6.a l * (residue_matrix_condition_6.p l C ^ 2 + 2 * l * residue_matrix_condition_6.p l C + l - residue_matrix_condition_6.Q l C) := by
    linear_combination hp
  have h_ne_zero_1125 : δ (residue_matrix_condition_6.a l) = -(2 * residue_matrix_condition_6.a l ^ 2 * (2 * l - 1)) := by
    have h := congrArg δ h_loc_7121
    have hδ2 : δ (2 : characteristic_locus) = 0 := by
      have h2 := δ.map_natCast 2
      rwa [Nat.cast_ofNat] at h2
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hδ, hδ2] at h
    linear_combination (residue_matrix_condition_6.a l) * h - δ (residue_matrix_condition_6.a l) * h_loc_7121
  intro i
  fin_cases i
  · show δ l = MvPolynomial.aeval (residue_matrix_condition_6.has_deriv_at_matrix_subst l C) (residue_matrix_condition_6.D ℤ (residue_matrix_condition_6.weierstrass_coordinates ℤ))
    rw [residue_matrix_condition_6.weierstrass_coordinate_deriv_eq_one, map_one, hδ]
  · show δ (residue_matrix_condition_6.a l) = MvPolynomial.aeval (residue_matrix_condition_6.has_deriv_at_matrix_subst l C) (residue_matrix_condition_6.D ℤ (residue_matrix_condition_6.weierstrass_index_1 ℤ))
    rw [residue_matrix_condition_6.derivative_weierstrass_index]
    simp [residue_matrix_condition_6.weierstrass_index_1, residue_matrix_condition_6.weierstrass_coordinates, residue_matrix_condition_6.has_deriv_at_matrix_subst, h_ne_zero_1125]
  · show δ (residue_matrix_condition_6.P l C) = MvPolynomial.aeval (residue_matrix_condition_6.has_deriv_at_matrix_subst l C) (residue_matrix_condition_6.D ℤ (residue_matrix_condition_6.weierstrass_aux_coordinates ℤ))
    rw [residue_matrix_condition_6.derivation_polynomial_of_coordinate_one]
    simp [residue_matrix_condition_6.weierstrass_index_1, residue_matrix_condition_6.weierstrass_coordinates, residue_matrix_condition_6.weierstrass_aux_coordinates, residue_matrix_condition_6.weierstrass_coordinates_1, residue_matrix_condition_6.weierstrass_coordinate_data, residue_matrix_condition_6.has_deriv_at_matrix_subst, residue_matrix_condition_6.P, h_mem_1783, hδ]
    linear_combination -h_loc_7121
  · show δ (residue_matrix_condition_6.Q l C) = MvPolynomial.aeval (residue_matrix_condition_6.has_deriv_at_matrix_subst l C) (residue_matrix_condition_6.D ℤ (residue_matrix_condition_6.weierstrass_coordinates_1 ℤ))
    rw [residue_matrix_condition_6.deriv_weierstrass_coordinate]
    simp [residue_matrix_condition_6.weierstrass_index_1, residue_matrix_condition_6.weierstrass_aux_coordinates, residue_matrix_condition_6.weierstrass_coordinates_1, residue_matrix_condition_6.weierstrass_index_2, residue_matrix_condition_6.has_deriv_at_matrix_subst, residue_matrix_condition_6.P, h_le_6249, val_151, valuation_condition_of_analytic_hypotheses]
    ring
  · show δ (residue_matrix_condition_6.R l C) = MvPolynomial.aeval (residue_matrix_condition_6.has_deriv_at_matrix_subst l C) (residue_matrix_condition_6.D ℤ (residue_matrix_condition_6.weierstrass_index_2 ℤ))
    rw [residue_matrix_condition_6.deriv_weierstrass_index]
    simp [residue_matrix_condition_6.weierstrass_index_1, residue_matrix_condition_6.weierstrass_aux_coordinates, residue_matrix_condition_6.weierstrass_coordinates_1, residue_matrix_condition_6.weierstrass_index_2, residue_matrix_condition_6.has_deriv_at_matrix_subst, residue_matrix_condition_6.P, h_loc_23798, val_151, valuation_condition_of_analytic_hypotheses]
    ring

end

end residue_matrix_condition_6.V.RationalCoefficients
