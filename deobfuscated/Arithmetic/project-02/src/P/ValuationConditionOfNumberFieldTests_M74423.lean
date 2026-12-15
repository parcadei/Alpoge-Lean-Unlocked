import P.BaseChangeDegreeDiscriminantBound_M43311
import P.ExistsCountableCompatibleExtension_M05979

namespace w_arith.UniformTestBounds
open ValuationSchemes

set_option linter.unusedVariables false in
theorem valuation_condition_of_number_field_tests (h : NumberFieldTests) : number_field_valuation_condition_1 := by
  intro F _ _
  refine ⟨fun ι _ ρ hρ => ?_, fun M => ⟨fun U A hU h hA h0 => monodromy_comparison_coefficient M hU hA h0, fun F' _ i M' h => ?_⟩⟩
  · obtain ⟨M, U, hU⟩ := base_change_degree_discriminant_bound ρ hρ
    refine ⟨M, U, hU, fun y => ?_⟩
    obtain ⟨W, hW⟩ := degree_supermodular_on_lattice M y
    exact ⟨W, hW.1, fun j hj hA => hW.pow_mul_mem_of_span_mul_le (hU j hj) hA⟩
  · obtain ⟨π, hπ, e⟩ := exists_hom_of_period_map M i M' h
    exact ⟨π, hπ, fun y => (spec_map_commutes_iff M i M' π y).2 e⟩

end w_arith.UniformTestBounds
