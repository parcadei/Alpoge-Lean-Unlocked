import P.ExistsCommonHomogeneousDenominator_M98608
import P.NumberFieldExtensionConditionHolds_M32347
import P.ComputableOfSoundAndComplete_M96190
import P.DiscreteOfIntegerCoordinates_M72936
import P.SubmoduleGroupProperty_M32229
import P.LocalImplicitFunctionEstimate_M67515
import P.FieldBoundOfComputable_M76701

namespace NumberFieldEmbeddings_1

open Eff_100

theorem lattice_matrix_height_condition.field_condition_of_computable {β : ℕ → ℕ} (h : lattice_matrix_height_condition β) (hβ : Computable β) :
    effective_subfield_condition β :=
  number_field_bound_of_residue_orbit hβ residue_matrix_bound_1 number_field_matrix_spec (field_coordinate_relations_of_computable residue_matrix_bound_1 (h.computable_bound_of_matrix_height hβ))
    (computable_ring_condition hβ (h.period_height_of_matrix_condition hβ)) number_field_extension_condition_holds_15 number_field_prime_condition_holds_1 submodule_group_property

theorem constant_arithmetic_bound [Primcodable Alg_100] (field : algebraic_numbers_coding_condition) (search : algebraic_coding_condition)
    (h : NumberFieldPolynomials_2.ValuationIntegralityCriterion ∨ w_arith.AbelianHeights_1.number_field_arithmetic_condition_5) (b : ℕ) : bounded_search_condition fun _ => b :=
  have ⟨_, _, h, level⟩ := exists_polynomial_growth_multiple_1 h
  computable_of_sound_and_complete field (.const b) (field_condition_of_matrix_data number_field_extension_condition_holds_15)
    ((matrix_height_const h level b).field_condition_of_computable (.const b)) search

theorem embedding_condition_transfer (search : algebraic_coding_condition) : subfield_effectivity_condition :=
  ⟨exists_primcodable_algebraic_numbers, fun field => ⟨fun h => constant_arithmetic_bound field search (.inl h), fun h =>
    computable_of_sound_and_complete field .id (field_condition_of_matrix_data number_field_extension_condition_holds_15) ((matrix_height_id h).field_condition_of_computable .id) search⟩⟩

end NumberFieldEmbeddings_1
