import P.EncodingBound_M14806
noncomputable section
namespace w_arith.EffectiveForm_1
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable MultivariateRelations

theorem mv_polynomial_field_restriction : intermediate_field_polynomial_condition_46 := by
  intro T S C
  obtain ⟨LocalSubgroupData, h_arg_12233, h_loc_20603⟩ := S.list
  obtain ⟨N, cN, hN⟩ := computable_negation_of_scale_test C
  obtain ⟨Z, nat_matrix_cast, int_109⟩ := computable_polynomial_zero_test T
  obtain ⟨A, isa_101, hA⟩ := computable_list_conjunction T
  obtain ⟨U, h_loc_11205, hU⟩ := computable_signed_family_reduction T
  obtain ⟨uniform_transform_bound_3, h_arg_14770, h_le_4422⟩ := S.prog _ _ N cN
  obtain ⟨matrix_transformation_group, h_arg_6807, h_iff_52⟩ := S.prog _ _ Z nat_matrix_cast
  obtain ⟨fib_100, h_arg_13904, h_mem_251⟩ := S.prog _ _ A isa_101
  obtain ⟨representation_unit_subgroup, h_arg_6573, hGU⟩ := S.prog _ _ U h_loc_11205
  have maps_to_sup : SublatticeShiftAndTailConditions fun b : ℕ => matrix_transformation_group (LocalSubgroupData (b + (LocalSubgroupData (b * b + b) + 2) ^ 2)) := by fun_prop
  have h_mem_1071 : SublatticeShiftAndTailConditions fun b : ℕ => representation_unit_subgroup ((b + LocalSubgroupData ((b + 2) ^ 2 + 1) + 1) ^ 2) := by fun_prop
  have is_term_binary_apply : SublatticeShiftAndTailConditions fun b : ℕ => fib_100 (LocalSubgroupData b) := by fun_prop
  refine ⟨fun b => encode ([[(false, [])]] : List Sea_100) + matrix_transformation_group (LocalSubgroupData (b + (LocalSubgroupData (b * b + b) + 2) ^ 2)) + uniform_transform_bound_3 b +
    fib_100 (LocalSubgroupData b) + representation_unit_subgroup ((b + LocalSubgroupData ((b + 2) ^ 2 + 1) + 1) ^ 2),
    ((((SublatticeShiftAndTailConditions.const _).add maps_to_sup).add h_arg_14770).add is_term_binary_apply).add h_mem_1071, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun V p b => MultivariateRelations.bounded_locus_condition.mono (bounded_locus_const V p) (by omega)
  · exact fun V p b hp => MultivariateRelations.bounded_locus_condition.mono (scale_estimate_of_growth_duality T h_loc_20603 int_109 h_iff_52 V p b hp) (by omega)
  · exact fun V R b h => MultivariateRelations.bounded_locus_condition.mono (bounded_locus_neg hN h_le_4422 V R b h) (by omega)
  · exact fun V J _ R b blo_104 h => MultivariateRelations.bounded_locus_condition.mono (bounded_locus_indexed_family hA h_mem_251 h_loc_20603 V J R b blo_104 h) (by omega)
  · exact fun V W R b h => MultivariateRelations.bounded_locus_condition.mono (bounded_locus_change_variables S hU hGU h_loc_20603 V W R b h) (by omega)
  · intro V R e b h he
    obtain ⟨E, hE, hR⟩ := bounded_locus_transform S hU hGU h_loc_20603 V R e b h he
    exact ⟨E, hE.trans (by omega), hR⟩

end w_arith.EffectiveForm_1
