import P.DecidableAlgebraicTablesOfCoding_M22124
import P.ValuationMonomialLtComparison_M47524
import P.FieldConditionOfComputable_M11722
import P.ExistsGroupHomOfMulOnPoints_M84162

namespace NumberFieldEmbeddings_1

open Eff_100

theorem CompatiblePolynomialPresentation.uniformization_kernel_comparison {K : Equ_100} {x : intermediate_field_type} {A B : Abe_100 K} (h : CompatiblePolynomialPresentation x A) (k : CompatiblePolynomialPresentation x B) :
    Isomorphic_1 A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact affine_cover_comparison c c' (fun y => (h y).trans (k y).symm) z z'

theorem computable_list_property : algebraic_coding_condition := computable_list_of_decidable_algebraic_tables decidable_algebraic_tables_of_coding

theorem intermediate_field_condition_9 : subfield_effectivity_condition := embedding_condition_transfer computable_list_property

theorem constant_field_bound_of_arithmetic [Primcodable Alg_100] (field : algebraic_numbers_coding_condition) (h : w_arith.AbelianHeights_1.number_field_arithmetic_condition_5) (b : ℕ) :
    bounded_search_condition fun _ => b := constant_arithmetic_bound field computable_list_property (.inr h) b

end NumberFieldEmbeddings_1
