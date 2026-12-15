module
public import P.NumberFieldDescentCondition_M83446
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Neron_1

def lang_silverman_constant_ne_bot_of_regular : Prop := field_embedding_principle fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AffineFunctionFieldModel L K g), m.Regular_1 →
  lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) → m.lang_silverman_constant ≠ ⊥

def arithmetic_specialization_condition_11 : Prop := intermediate_valuation_restriction → gram_sum_zero_base_change → additive_lattice_condition → extends_number_field_embedding → proper_flat_model_field_range_extension → lang_silverman_constant_ne_bot_of_regular

def auxiliary_bound_condition_5 : Prop := additive_lattice_condition → integral_subgroup_condition → padic_subfield_polynomial_continuity → derivation_iterate_bound → projective_point_field_condition → lang_silverman_constant_ne_bot_of_regular → equivariant_family_dedekind_field_condition →
  ∀ R C C', dedekind_uniform_bounds R C → uniform_height_bound_condition_1 C' → number_field_descent_condition_1

end w_arith.AbelianHeights_1.Dual
