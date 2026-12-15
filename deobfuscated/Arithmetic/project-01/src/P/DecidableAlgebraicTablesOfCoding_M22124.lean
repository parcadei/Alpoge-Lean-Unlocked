import P.ValuationCompatibleIffFiniteTests_M38350
import P.MemSpanIffOrthogonal_M38616
import P.ComputablePolynomialPredicate_M37635
import P.LocalImplicitFunctionEstimate_M67515

namespace NumberFieldEmbeddings_1

theorem decidable_algebraic_tables_of_coding [Primcodable Eff_100.Alg_100] (field : algebraic_numbers_coding_condition) : DecidableAlgebraicTables :=
  have : ind_102.val_166.ComputableAlgebraicArithmetic := ⟨field.1, field.2⟩
  ⟨exists_admissible_divisible_levels, valuation_list_representation, place_relation_criterion valuation_list_representation field,
    ind_102.PolynomialExtensions.computable_generated_membership ind_102.computable_ring_of_algebraic_arithmetic, mem_span_algebraic_image, mem_span_iff_vanishing⟩

end NumberFieldEmbeddings_1
